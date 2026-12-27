-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Entropy
public import QuarticField.FKG

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Association
open scoped ContDiff

variable {I : Type} [Fintype I] {m : ℕ}

def smear (w : Fin m → I → ℝ) (x : I → ℝ) (i : Fin m) :=
  ∑ j, w i j * x j

theorem monotone_smear {w : Fin m → I → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    Monotone (smear w) :=
  fun _ _ h i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw i j)

theorem complement_mono {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hc : ∀ x, ‖fderiv ℝ g x‖ ≤ C) :
    Monotone (fun y => C * (∑ i, y i) - g y) := by
  intro x y h
  have hC := (norm_nonneg _).trans (hc 0)
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable (by simp) z) (fun z _ => hc z)
    (convex_univ (𝕜 := ℝ)) (Set.mem_univ x) (Set.mem_univ y)
  have h2 : ‖y-x‖ ≤ ∑ i, (y i-x i) := by
    have hn (i) (_ : i ∈ Finset.univ) := sub_nonneg.mpr (h i)
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hn)]
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr (h i))]
    exact Finset.single_le_sum hn (Finset.mem_univ _)
  rw [Real.norm_eq_abs] at h1
  rw [Finset.sum_sub_distrib] at h2
  linarith only [(le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hC))]

variable {P Q : Measure (I → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem sum_smear (w : Fin m → I → ℝ) (hi : ∀ i, Integrable (fun x => x i) P) :
    Integrable (fun x => ∑ i, smear w x i) P ∧
    (∫ x, ∑ i, smear w x i ∂P) = ∑ i, ∑ j, w i j * (∫ x, x j ∂P) := by
  have h (i) (j) (_ : j ∈ Finset.univ) := (hi j).const_mul (w i j)
  have hm (i) (_ : i ∈ Finset.univ) :
      Integrable (fun x => smear w x i) P := integrable_finsetSum _ (h i)
  refine ⟨integrable_finsetSum _ hm,?_⟩
  rw [integral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smear, integral_finsetSum _ (h i), integral_const_mul]

theorem cylinder_gap (h : Related P Q)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hc : ∀ x, ‖fderiv ℝ g x‖ ≤ C) (hb : ∀ x, |g x| ≤ C)
    {w : Fin m → I → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hi : ∀ i, Integrable (fun x => x i) P) (hj : ∀ i, Integrable (fun x => x i) Q)
    {ε : ℝ} (he : ∀ i j, w i j ≠ 0 → (∫ x, x j ∂Q) - (∫ x, x j ∂P) ≤ ε) :
    (∫ x, g (smear w x) ∂Q) - (∫ x, g (smear w x) ∂P) ≤
      C * (∑ i, ∑ j, w i j) * ε := by
  have hC := (norm_nonneg _).trans (hc 0)
  have ht : Measurable (smear w) := by unfold smear; fun_prop
  have gm := hg.continuous.measurable.comp ht
  have gx (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
      Integrable (fun x => g (smear w x)) μ := Integrable.of_bound gm.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)
  obtain ⟨hp,hp'⟩ := sum_smear w hi
  obtain ⟨hq,hq'⟩ := sum_smear w hj
  let F := fun x => C * (∑ i, smear w x i) - g (smear w x)
  have hs : Measurable (fun x : Fin m → ℝ => ∑ i, x i) := by fun_prop
  have hm : Measurable F := (measurable_const.mul (hs.comp ht)).sub gm
  have hu := h.monotone hm ((complement_mono hg hc).comp (monotone_smear hw))
    ((hp.const_mul _).sub (gx P)) ((hq.const_mul _).sub (gx Q))
  unfold F at hu
  rw [integral_sub (hp.const_mul _) (gx P), integral_sub (hq.const_mul _) (gx Q),
    integral_const_mul, integral_const_mul, hp', hq'] at hu
  have hs : (∑ i, ∑ j, w i j * (∫ x, x j ∂Q)) - (∑ i, ∑ j, w i j * (∫ x, x j ∂P)) ≤
      (∑ i, ∑ j, w i j) * ε := by
    simp only [← Finset.sum_sub_distrib, Finset.sum_mul, ← mul_sub]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : w i j = 0
    · simp [h0]
    exact mul_le_mul_of_nonneg_left (he i j h0) (hw _ _)
  linarith only [hu, mul_le_mul_of_nonneg_left hs hC]

end BoundaryCost

end QuarticField
end
