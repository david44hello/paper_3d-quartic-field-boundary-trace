-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

-- Modified to import the finite normalization from the shared statement definitions.
public import QuarticField.Definitions

@[expose] public section

open MeasureTheory
open scoped Classical

noncomputable section

namespace LatticeGibbs.Quartic

variable {V : Type} [Fintype V]

variable (J : V → V → ℝ) (h r lam : V → ℝ)

@[simp] theorem coe_gibbsLaw (hlam : ∀ i, 0 < lam i) :
    (gibbsLaw J h r lam hlam : Measure (V → ℝ)) = gibbsMeasure J h r lam :=
  rfl

theorem integral_gibbsMeasure (hlam : ∀ i, 0 < lam i) (F : (V → ℝ) → ℝ) :
    (∫ x, F x ∂gibbsMeasure J h r lam) = gibbsMean J h r lam F := by
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density J h r lam) (by simp)]
  simp only [toReal_density J h r lam hlam, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, gibbsMean, div_eq_mul_inv, mul_comm]

theorem integrable_gibbsMeasure (hlam : ∀ i, 0 < lam i)
    {F : (V → ℝ) → ℝ}
    (hF : Integrable (fun x => weight J h r lam x * F x)) :
    Integrable F (gibbsMeasure J h r lam) := by
  rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_density J h r lam) (by simp)]
  simp only [toReal_density J h r lam hlam, smul_eq_mul, mul_assoc]
  exact hF.const_mul (partitionFn J h r lam)⁻¹

theorem integrable_exp_sqSum (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    Integrable (fun x => Real.exp (t * sqSum x)) (gibbsMeasure J h r lam) :=
  integrable_gibbsMeasure J h r lam hlam
    (integrable_weight_mul_exp_sqSum J h r lam hlam t)

theorem integrable_eval (hlam : ∀ i, 0 < lam i) (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => MvPolynomial.eval x p) (gibbsMeasure J h r lam) :=
  integrable_gibbsMeasure J h r lam hlam
    (integrable_weight_mul_eval J h r lam hlam p)

theorem integrable_abs_eval (hlam : ∀ i, 0 < lam i) (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => |MvPolynomial.eval x p|) (gibbsMeasure J h r lam) :=
  (integrable_eval J h r lam hlam p).abs

theorem integrable_abs_monomial (hlam : ∀ i, 0 < lam i) (n : V → ℕ) :
    Integrable (fun x : V → ℝ => |∏ i, x i ^ n i|) (gibbsMeasure J h r lam) := by
  simpa only [map_prod, map_pow, MvPolynomial.eval_X] using
    integrable_abs_eval J h r lam hlam (∏ i : V, MvPolynomial.X i ^ n i)

theorem integrable_coordProd (hlam : ∀ i, 0 < lam i)
    {ι : Type*} (s : Finset ι) (z : ι → V) :
    Integrable (fun x : V → ℝ => ∏ k ∈ s, x (z k)) (gibbsMeasure J h r lam) := by
  simpa only [map_prod, MvPolynomial.eval_X] using
    integrable_eval J h r lam hlam (∏ k ∈ s, MvPolynomial.X (z k))

theorem integrable_abs_coordProd (hlam : ∀ i, 0 < lam i)
    {ι : Type*} (s : Finset ι) (z : ι → V) :
    Integrable (fun x : V → ℝ => |∏ k ∈ s, x (z k)|) (gibbsMeasure J h r lam) :=
  (integrable_coordProd J h r lam hlam s z).abs

theorem integrable_pair (hlam : ∀ i, 0 < lam i) (i j : V) :
    Integrable (fun x : V → ℝ => x i * x j) (gibbsMeasure J h r lam) := by
  have hmul : (fun x : V → ℝ => x i * x j) =
      (fun x => MvPolynomial.eval x (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial V ℝ)) := by
    funext x
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rw [hmul]
  exact integrable_eval J h r lam hlam _

theorem pairMean_eq (i j : V) :
    pairMean J h r lam i j =
      (∫ x, weight J h r lam x * (x i * x j)) / partitionFn J h r lam :=
  rfl

theorem pairMean_eq_integral (hlam : ∀ i, 0 < lam i) (i j : V) :
    pairMean J h r lam i j =
      ∫ x : V → ℝ, x i * x j ∂(gibbsLaw J h r lam hlam : Measure (V → ℝ)) :=
  (integral_gibbsMeasure J h r lam hlam (fun x => x i * x j)).symm

theorem pairMean_comm (i j : V) :
    pairMean J h r lam i j = pairMean J h r lam j i := by
  unfold pairMean
  congr 1
  funext x
  exact mul_comm _ _

theorem integral_comp_perm (e : Equiv.Perm V) (F : (V → ℝ) → ℝ) :
    (∫ x : V → ℝ, F (fun i => x (e i))) = ∫ x, F x := by
  let L : (V → ℝ) →L[ℝ] (V → ℝ) :=
    { toFun := fun x i => x (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun i => continuous_apply (e i) }
  have hi : Function.Injective L := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun hxy j
  have hs : Function.Surjective L := by
    intro y
    refine ⟨fun i => y (e.symm i), ?_⟩
    funext i
    change y (e.symm (e i)) = y i
    rw [Equiv.symm_apply_apply]
  have hchange (G : (V → ℝ) → ℝ) :
      (∫ y, G y) = |L.det| * (∫ x, G (L x)) := by
    have hd : ∀ x ∈ (Set.univ : Set (V → ℝ)),
        HasFDerivWithinAt L L Set.univ x :=
      fun _ _ => L.hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn L Set.univ := hi.injOn
    have hu : MeasurableSet (Set.univ : Set (V → ℝ)) := MeasurableSet.univ
    have himage : (∫ y in L '' Set.univ, G y) =
        ∫ x in Set.univ, |L.det| • G (L x) := by
      apply integral_image_eq_integral_abs_det_fderiv_smul (f' := fun _ => L) <;>
        assumption
    simpa only [Set.image_univ, hs.range_eq, setIntegral_univ, smul_eq_mul,
      integral_const_mul] using himage
  have hsq (x : V → ℝ) : sqSum (L x) = sqSum x :=
    Equiv.sum_comp e (fun i => x i ^ 2)
  have hdet : |L.det| = 1 := by
    have hg := hchange (fun x => Real.exp (-sqSum x))
    simp only [hsq] at hg
    apply mul_right_cancel₀ (integral_exp_neg_sqSum_pos (V := V)).ne'
    rw [one_mul]
    exact hg.symm
  have hf := hchange F
  rw [hdet, one_mul] at hf
  exact hf.symm

theorem logWeight_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (x : V → ℝ) :
    logWeight J h r lam (fun i => x (e i)) = logWeight J h r lam x := by
  unfold logWeight
  congr 1
  · simpa only [hh, hr, hl] using
      Equiv.sum_comp e (fun i => h i * x i - (r i / 2) * x i ^ 2 - lam i * x i ^ 4)
  · congr 1
    refine Eq.trans ?_ (Equiv.sum_comp e (fun i => ∑ j, J i j * x i * x j))
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [hJ] using
      Equiv.sum_comp e (fun j => J (e i) j * x (e i) * x j)

theorem weight_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (x : V → ℝ) :
    weight J h r lam (fun i => x (e i)) = weight J h r lam x :=
  congrArg Real.exp (logWeight_perm J h r lam e hJ hh hr hl x)

theorem gibbsMean_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (F : (V → ℝ) → ℝ) :
    gibbsMean J h r lam (fun x => F (fun i => x (e i))) =
      gibbsMean J h r lam F := by
  unfold gibbsMean
  refine congrArg (fun z : ℝ => z / partitionFn J h r lam) ?_
  refine Eq.trans ?_ (integral_comp_perm e (fun x => weight J h r lam x * F x))
  apply integral_congr_ae
  filter_upwards with x
  rw [weight_perm J h r lam e hJ hh hr hl x]

theorem integral_gibbsMeasure_perm (hlam : ∀ i, 0 < lam i) (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (F : (V → ℝ) → ℝ) :
    (∫ x : V → ℝ, F (fun i => x (e i)) ∂gibbsMeasure J h r lam) =
      ∫ x, F x ∂gibbsMeasure J h r lam := by
  rw [integral_gibbsMeasure J h r lam hlam, integral_gibbsMeasure J h r lam hlam]
  exact gibbsMean_perm J h r lam e hJ hh hr hl F

theorem pairMean_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (i j : V) :
    pairMean J h r lam (e i) (e j) = pairMean J h r lam i j :=
  gibbsMean_perm J h r lam e hJ hh hr hl (fun x => x i * x j)

end LatticeGibbs.Quartic

end
