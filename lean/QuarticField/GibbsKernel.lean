-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Conditioning

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace Split
variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)

omit [Fintype I] [DecidablePred A] in
theorem left_measurable : Measurable (left A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

omit [Fintype I] [DecidablePred A] in
theorem right_measurable : Measurable (right A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem kernel_measurable (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ} (hf : Measurable F) :
    Measurable (kernel A J h r l F) := by
  have hw : Continuous (Function.uncurry (inside A J h r l)) := by
    unfold Function.uncurry inside weight logWeight source
    fun_prop
  have hn : Measurable (fun y => ∫ x, inside A J h r l y x * F (join A x y)) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact hw.measurable.mul (hf.comp ((split A).symm.measurable.comp measurable_swap))
  have hd : Measurable (fun y => ∫ x, inside A J h r l y x) :=
    hw.stronglyMeasurable.integral_prod_right.measurable
  have eq (y) : kernel A J h r l F y =
      (∫ x, inside A J h r l y x * F (join A x y)) / ∫ x, inside A J h r l y x := by
    rw [kernel, law, integral_gibbsMeasure _ _ _ (left A l) (fun i => hl i.val)]
    rfl
  simp_rw [funext eq]
  exact hn.div hd

theorem law_prob (hl : ∀ i, 0 < l i) (y : Out A → ℝ) :
    IsProbabilityMeasure (law A J h r l y) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun i => hl i.val)

theorem kernel_bound (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ}
    {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) (y : Out A → ℝ) :
    |kernel A J h r l F y| ≤ M := by
  have := law_prob A J h r l hl y
  simpa only [kernel, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := law A J h r l y)
      (f := fun x => F (join A x y)) (C := M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hb _))

theorem kernel_right (hl : ∀ i, 0 < l i) (H : (Out A → ℝ) → ℝ) (y : Out A → ℝ) :
    kernel A J h r l (H ∘ right A) y = H y := by
  have := law_prob A J h r l hl y
  simp only [kernel, Function.comp_apply, (projections A _ y).2, integral_const,
    probReal_univ, one_smul]

/-- Resampling an arbitrary block preserves the full law; no
restriction to cylinder events of positive exterior probability. -/
theorem resample (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    (∫ φ, F φ ∂gibbsMeasure J h r l) =
      ∫ φ, kernel A J h r l F (right A φ) ∂gibbsMeasure J h r l := by
  let H := kernel A J h r l F
  have hh := kernel_measurable A J h r l hl hf
  have hu := kernel_bound A J h r l hl hb
  change _ = ∫ φ, (H ∘ right A) φ ∂gibbsMeasure J h r l
  rw [integration A J h r l sym hl F (bounded_weight _ _ _ _ hl hf hb),
    integration A J h r l sym hl (H ∘ right A)
      (bounded_weight _ _ _ _ hl (hh.comp (right_measurable A)) (M := M) (fun _ => hu _))]
  exact integral_congr_ae (ae_of_all _ fun y =>
    congrArg (marginal A J h r l y * ·) (kernel_right A J h r l hl H y).symm)

theorem block_conditional (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M)
    {H : (Out A → ℝ) → ℝ} (hh : Measurable H) {B : ℝ} (hu : ∀ y, |H y| ≤ B) :
    (∫ φ, F φ * H (right A φ) ∂gibbsMeasure J h r l) =
      ∫ φ, kernel A J h r l F (right A φ) * H (right A φ) ∂gibbsMeasure J h r l := by
  have hm : Measurable (fun φ => F φ * H (right A φ)) :=
    hf.mul (hh.comp (right_measurable A))
  have hx (φ) : |F φ * H (right A φ)| ≤ M*B := by
    rw [abs_mul]
    exact mul_le_mul (hb _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hb φ))
  rw [resample A J h r l sym hl hm hx]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  unfold kernel
  simp_rw [(projections A _ _).2]
  rw [integral_mul_const]

end Split

end QuarticField
end
