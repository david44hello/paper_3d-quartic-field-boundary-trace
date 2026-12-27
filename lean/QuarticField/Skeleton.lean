-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.IBP
public import QuarticField.Barrier
public import QuarticField.Hessian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open LatticeGibbs.Quartic MvPolynomial

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ)

theorem pair_symm (i j : I) : pair J r L i j = pair J r L j i := by
  unfold pair
  exact integral_congr_ae (Eventually.of_forall fun φ => mul_comm _ _)

/-- Off-diagonal equation of motion, including the diagonal source. -/
theorem pair_motion [DecidableEq I] (sym : ∀ i j, J i j = J j i) (hl : 0 < L)
    (i y : I) :
    r i * pair J r L i y +
    4 * L * (∫ φ, φ i ^ 3 * φ y ∂gibbsMeasure J 0 r (fun _ => L)) -
    (∑ j, J i j * pair J r L j y) = if i = y then 1 else 0 := by
  let μ := gibbsMeasure J 0 r (fun _ => L)
  let W := weight J 0 r (fun _ => L)
  let D (φ : I → ℝ) := 0 - r i * φ i - 4 * L * φ i ^ 3 + ∑ j, J i j * φ j
  let δ : ℝ := if i = y then 1 else 0
  have hL : ∀ _ : I, 0 < L := fun _ => hl
  have hi : Integrable (fun φ => W φ * D φ * φ y) := by
    let p : MvPolynomial I ℝ :=
      0 - C (r i) * X i - C (4*L) * X i ^ 3 + ∑ j, C (J i j) * X j
    convert integrable_weight_mul_eval J 0 r (fun _ => L) hL (p * X y) using 1
    funext φ
    simp [p, D, W, mul_assoc]
  have hj : Integrable (fun φ => W φ * φ y) := by
    simpa [W] using integrable_weight_mul_eval J 0 r (fun _ => L) hL (X y)
  have hb : (∫ φ, W φ * δ) = -(∫ φ, W φ * D φ * φ y) := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (I → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := W) (f' := fun φ => W φ * D φ)
      (g := fun φ => φ y) (g' := fun _ => δ) (v := Pi.single i 1)
      hi ((integrable_weight J 0 r (fun _ => L) hL).mul_const δ) hj
      (fun φ _ => hasLineDerivAt_weight J 0 r (fun _ => L) sym i φ) ?_
    intro φ _
    change HasDerivAt (fun t : ℝ => φ y + t * (Pi.single i 1 : I → ℝ) y) δ 0
    have he : (Pi.single i 1 : I → ℝ) y = δ := by simp [Pi.single_apply, δ, eq_comm]
    rw [he]
    exact (hasDerivAt_mul_const δ).const_add (φ y)
  have hz : (∫ _φ, δ ∂μ) = -(∫ φ, D φ * φ y ∂μ) := by
    unfold μ
    rw [integral_gibbsMeasure _ _ _ _ hL, integral_gibbsMeasure _ _ _ _ hL]
    simpa only [gibbsMean, W, mul_assoc, neg_div] using
      congrArg (fun t : ℝ => t / partitionFn J 0 r (fun _ => L)) hb
  have hp : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure _ _ _ _ hL
  have hxy (x : I) : Integrable (fun φ : I → ℝ => φ x * φ y) μ := by
    simpa only [pow_one] using integrable_coord_pow_mul J 0 r (fun _ => L) hL x y 1
  have hxy3 := (integrable_coord_pow_mul J 0 r (fun _ => L) hL i y 3).const_mul (4*L)
  have he (φ : I → ℝ) : D φ * φ y =
      -(r i * (φ i * φ y)) - 4*L * (φ i ^ 3 * φ y) + ∑ j, J i j * (φ j * φ y) := by
    simp only [D, add_mul, sub_mul, neg_mul, Finset.sum_mul, mul_assoc, zero_sub]
  have hj' (j : I) (_ : j ∈ Finset.univ) := (hxy j).const_mul (J i j)
  have hr : Integrable (fun φ : I → ℝ => -(r i * (φ i * φ y))) μ :=
    ((hxy i).const_mul (r i)).neg
  simp_rw [he] at hz
  rw [integral_const, probReal_univ, one_smul, integral_add (hr.sub' hxy3)
    (integrable_finsetSum _ hj'), integral_sub hr hxy3, integral_neg, integral_finsetSum _ hj'] at hz
  simp only [integral_const_mul] at hz
  unfold pair
  change _ = δ
  unfold μ at hz
  linarith only [hz]

/-- Edge weights and the remaining potential, in counting-measure units.
On the torus use L = λ a³ and r = 6a + a³ times the bare mass. -/
def conductance (P : I → I → ℝ) (i j : I) := J i j + 96 * L^2 * P i j ^ 3

def potential (P : I → I → ℝ) (i : I) :=
  r i + 12 * L * P i i - ∑ j, conductance J L P i j

omit [Fintype I] in
theorem conductance_symm (sym : ∀ i j, J i j = J j i)
    {P : I → I → ℝ} (hs : ∀ i j, P i j = P j i) (i j : I) :
    conductance J L P i j = conductance J L P j i := by
  simp only [conductance, sym i j, hs i j]

end Surface

namespace Inputs
open LatticeGibbs.Quartic Surface

end Inputs

namespace Surface
open Barrier
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The surface skeleton bound with arbitrary diagonal penalty. -/
theorem skeleton (input : Inputs.FirstSkeleton) {J : I → I → ℝ} (r m : I → ℝ) (k : ℝ)
    {L : ℝ} (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (diag : ∀ i, J i i = 0) (hl : 0 < L) (i y : I) :
    let P := penalized J r L m k
    applyOp (potential J r L P) (conductance J L P) (fun j => P j y) i +
      k*m i * P i y ≤ if i = y then 1 else 0 := by
  let P := penalized J r L m k
  let d (j : I) := r j + k*m j
  have he := pair_motion J d L sym hl i y
  have h := mul_le_mul_of_nonneg_left (input I J d L sym nn diag hl i y)
    (by positivity : 0 ≤ 4*L)
  have hsum : (∑ j, conductance J L P i j * P j y) =
      (∑ j, J i j * P j y) + 96*L^2 * ∑ j, P i j ^ 3 * P j y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold conductance; ring
  change applyOp _ _ (fun j => P j y) i + k*m i * P i y ≤ _
  rw [← he]
  unfold applyOp potential
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum]
  dsimp only [P, penalized, d] at *
  linarith only [h]

end Surface

end QuarticField
end
