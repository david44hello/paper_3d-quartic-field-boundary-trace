-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GibbsKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Split
open LatticeGibbs.Quartic
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

def normalized (μ : Measure Ω) (S : Set Ω) := (μ S)⁻¹ • μ.restrict S

theorem normalized_prob (μ : Measure Ω) [IsFiniteMeasure μ] {S : Set Ω}
    (h : 0 < μ S) : IsProbabilityMeasure (normalized μ S) := by
  constructor
  rw [normalized, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)

theorem normalized_integral (μ : Measure Ω) (S : Set Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂normalized μ S) = (∫ x in S, f x ∂μ) / μ.real S := by
  rw [normalized, integral_smul_measure, measureReal_def, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)
variable {S : Set (In A → ℝ)} {T : Set (Out A → ℝ)}

def joint (S : Set (In A → ℝ)) (T : Set (Out A → ℝ)) :=
  {φ | left A φ ∈ S ∧ right A φ ∈ T}

omit [Fintype I] [DecidablePred A] in
theorem joint_measurable (hs : MeasurableSet S) (ht : MeasurableSet T) :
    MeasurableSet (joint A S T) :=
  ((left_measurable A) hs).inter ((right_measurable A) ht)

def conditional (S : Set (In A → ℝ)) (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ x, F (join A x y) ∂normalized (law A J h r l y) S

theorem conditional_measurable (hl : ∀ i, 0 < l i) (hs : MeasurableSet S)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) :
    Measurable (conditional A J h r l S F) := by
  let E := left A ⁻¹' S
  have he : MeasurableSet E := left_measurable A hs
  have eq : conditional A J h r l S F =
      kernel A J h r l (E.indicator F) / kernel A J h r l (E.indicator (fun _ => 1)) := by
    ext y
    have hx (G : (I → ℝ) → ℝ) : kernel A J h r l (E.indicator G) y =
        ∫ x in S, G (join A x y) ∂law A J h r l y := by
      rw [kernel, ← integral_indicator hs]
      exact integral_congr_ae (ae_of_all _ fun x => by
        by_cases h : x ∈ S <;> simp [E, Set.indicator, (projections A x y).1, h])
    rw [conditional, normalized_integral, Pi.div_apply, hx, hx, setIntegral_const, smul_eq_mul, mul_one]
  rw [eq]
  exact (kernel_measurable A J h r l hl (hf.indicator he)).div
    (kernel_measurable A J h r l hl (measurable_const.indicator he))

theorem conditional_bound (hl : ∀ i, 0 < l i)
    (hp : ∀ y, 0 < law A J h r l y S) {F : (I → ℝ) → ℝ}
    {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) (y : Out A → ℝ) :
    |conditional A J h r l S F y| ≤ M := by
  have := law_prob A J h r l hl y
  have := normalized_prob _ (hp y)
  simpa only [conditional, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := normalized (law A J h r l y) S)
      (f := fun x => F (join A x y)) (C := M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hb _))

/-- A product restriction does not introduce an extra interaction across
the interface. The inner normalizer depends on the exterior value only. -/
theorem factor_restricted (hl : ∀ i, 0 < l i) (hs : MeasurableSet S)
    (hp : ∀ y, 0 < law A J h r l y S)
    (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :
    kernel A J h r l ((joint A S T).indicator F) y =
    kernel A J h r l ((joint A S T).indicator
      (conditional A J h r l S F ∘ right A)) y := by
  have := law_prob A J h r l hl y
  by_cases hy : y ∈ T
  · have he (G : (I → ℝ) → ℝ) : kernel A J h r l ((joint A S T).indicator G) y =
        ∫ x in S, G (join A x y) ∂law A J h r l y := by
      rw [kernel, ← integral_indicator hs]
      exact integral_congr_ae (ae_of_all _ fun x => by
        by_cases h : x ∈ S <;>
          simp [Set.indicator, joint, (projections A x y).1, (projections A x y).2, h, hy])
    rw [he, he]
    simp_rw [Function.comp_apply, (projections A _ y).2]
    rw [setIntegral_const, smul_eq_mul, conditional, normalized_integral, mul_div_cancel₀]
    exact (ENNReal.toReal_pos (hp y).ne' (measure_ne_top _ _)).ne'
  · simp [kernel, Set.indicator, joint, (projections A _ y).2, hy]

theorem cut_resample (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hp : ∀ y, 0 < law A J h r l y S)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    let ν := normalized (gibbsMeasure J h r l) (joint A S T)
    (∫ φ, F φ ∂ν) = ∫ φ, conditional A J h r l S F (right A φ) ∂ν := by
  let G := conditional A J h r l S F ∘ right A
  have hg : Measurable G := (conditional_measurable A J h r l hl hs hf).comp (right_measurable A)
  let E := joint A S T
  have he := joint_measurable A hs ht
  have hM := (abs_nonneg _).trans (hb 0)
  have aux (u : (I → ℝ) → ℝ) (hu : ∀ x, |u x| ≤ M) (x) : |E.indicator u x| ≤ M := by
    by_cases hx : x ∈ E
    · simpa [hx] using hu x
    · simpa [hx] using hM
  dsimp only
  rw [normalized_integral, normalized_integral, ← integral_indicator he, ← integral_indicator he]
  congr 1
  conv_rhs => change ∫ φ, (joint A S T).indicator G φ ∂gibbsMeasure J h r l
  rw [resample A J h r l sym hl (hf.indicator he) (aux F hb),
    resample A J h r l sym hl (hg.indicator he)
      (aux G (fun x => conditional_bound A J h r l hl hp hb _))]
  exact integral_congr_ae (ae_of_all _ fun φ => factor_restricted A J h r l hl hs hp F (right A φ))

end Split

end QuarticField
end
