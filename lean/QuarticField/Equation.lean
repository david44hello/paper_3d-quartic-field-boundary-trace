-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.IBP

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic MvPolynomial
namespace Cut

variable {V : Type} [Fintype V] [DecidableEq V]
variable (J : V → V → ℝ) (h r l : V → ℝ)

/-- Equation of motion for a single spin from integration by parts with
the constant test one. -/
theorem motion (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i) (i : V) :
    let q := gibbsMeasure J h r l
    4 * l i * (∫ φ, φ i ^ 3 ∂q) = h i - r i * (∫ φ, φ i ∂q) +
      ∑ j, J i j * (∫ φ, φ j ∂q) := by
  dsimp only
  let D (φ : V → ℝ) := h i - r i * φ i - 4 * l i * φ i ^ 3 + ∑ j, J i j * φ j
  have hi : Integrable (fun φ => weight J h r l φ * D φ) := by
    let poly : MvPolynomial V ℝ :=
      C (h i) - C (r i) * X i - C (4*l i) * X i ^ 3 + ∑ j, C (J i j) * X j
    convert integrable_weight_mul_eval J h r l hl poly using 1
    funext φ
    simp [D, poly, map_sum]
  have hZ : (∫ φ : V → ℝ, weight J h r l φ * 0) =
      -(∫ φ : V → ℝ, weight J h r l φ * D φ * 1) := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (V → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := weight J h r l) (f' := fun x => weight J h r l x * D x)
      (g := fun _ => 1) (g' := fun _ => 0) (v := Pi.single i 1)
      ?_ ?_ ?_ (fun x _ => hasLineDerivAt_weight J h r l sym i x) ?_
    · simpa using hi
    · simp
    · simpa using integrable_weight J h r l hl
    · intro x _
      exact hasDerivAt_const _ _
  have hz : (∫ φ, D φ ∂gibbsMeasure J h r l) = 0 := by
    rw [integral_gibbsMeasure J h r l hl, gibbsMean]
    simp only [mul_zero, integral_zero, mul_one, zero_eq_neg] at hZ
    simp [hZ]
  have hm (j : V) : Integrable (fun φ : V → ℝ => φ j) (gibbsMeasure J h r l) := by
    simpa using integrable_coord_pow J h r l hl j 1
  have hint (j : V) (_ : j ∈ Finset.univ) := (hm j).const_mul (J i j)
  have hh : Integrable (fun _ => h i) (gibbsMeasure J h r l) := by
    have := isProbabilityMeasure_gibbsMeasure J h r l hl
    exact integrable_const _
  have hr := (hm i).const_mul (r i)
  have hc := (integrable_coord_pow J h r l hl i 3).const_mul (4*l i)
  have := isProbabilityMeasure_gibbsMeasure J h r l hl
  unfold D at hz
  rw [integral_add ((hh.sub' hr).sub' hc) (integrable_finsetSum _ hint),
    integral_sub (hh.sub' hr) hc, integral_sub hh hr, integral_finsetSum _ hint] at hz
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hz
  linarith

end Cut

end QuarticField
end
