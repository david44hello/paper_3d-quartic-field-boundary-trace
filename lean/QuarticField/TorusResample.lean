-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.StandardField
public import QuarticField.GlueKernel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace QuarticField.TorusResample
open scoped QuarticField.Patch

variable {P : State} {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}

def restriction (U : Set Space) (X : SobolevField) := observe U X.val

theorem measurable_restriction (U : Set Space) : Measurable (restriction U) :=
  (measurable_observe U).comp measurable_subtypeVal

/-- A conditional distribution on the genuine field space. Only its
target must be standard Borel, so the exterior observations can be arbitrary. -/
def conditional (ν : ProbabilityMeasure SobolevField) (U : Set Space) :
    Kernel (Inside U) SobolevField := by
  letI := nonempty_of_isProbabilityMeasure ν.toMeasure
  exact condDistrib id (restriction U) ν.toMeasure

instance conditional_markov (ν : ProbabilityMeasure SobolevField) (U : Set Space) :
    IsMarkovKernel (conditional ν U) := by
  unfold conditional
  infer_instance

/-- Read the given exterior restriction, draw a conditional Sobolev field,
and forget the proof of Sobolev regularity. -/
def transition (ν : ProbabilityMeasure SobolevField) (U : Set Space) : Kernel Field Field :=
  ((conditional ν U).comap (observe U) (measurable_observe U)).map Subtype.val

theorem transition_apply (ν : ProbabilityMeasure SobolevField) (U : Set Space) (X : Field) :
    transition ν U X = (conditional ν U (observe U X)).map Subtype.val := by
  rw [transition, Kernel.map_apply _ measurable_subtypeVal, Kernel.comap_apply]

instance transition_markov (ν : ProbabilityMeasure SobolevField) (U : Set Space) :
    IsMarkovKernel (transition ν U) := by
  constructor
  intro X
  rw [transition_apply]
  constructor
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ,measure_univ]

theorem output (ν : ProbabilityMeasure SobolevField) (U : Set Space) (X : Field) :
    ∃ ρ : ProbabilityMeasure SobolevField, ρ.toMeasure.map Subtype.val = transition ν U X :=
  ⟨⟨conditional ν U (observe U X),inferInstance⟩,(transition_apply ν U X).symm⟩

theorem eval_eq (ν : ProbabilityMeasure SobolevField) (U : Set Space)
    {f : Field → ℝ} (hf : Measurable f) (X : Field) :
    (∫ Y, f Y ∂transition ν U X) =
      ∫ Y, f Y.val ∂conditional ν U (observe U X) := by
  rw [transition_apply, integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]

theorem eval_measurable (ν : ProbabilityMeasure SobolevField) (U : Set Space)
    {f : Field → ℝ} (hf : Measurable f) :
    Measurable[regionSigma U] (fun X => ∫ Y, f Y ∂transition ν U X) := by
  have hm : Measurable (fun x => ∫ Y, f Y.val ∂conditional ν U x) :=
    ((hf.comp measurable_subtypeVal).stronglyMeasurable.integral_kernel
      (κ := conditional ν U)).measurable
  rw [funext (eval_eq ν U hf)]
  exact hm.comp (show Measurable[regionSigma U] (observe U) from Measurable.of_comap_le le_rfl)

/-- Pull an exterior event and both integrals back to the realization.
There the conditional-distribution formula applies to the identity random variable. -/
theorem set_integral {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    {f : Field → ℝ} (hf : Transition.TestBound f)
    {A : Set Field} (hA : MeasurableSet[regionSigma U] A) :
    (∫ X in A, ∫ Y, f Y ∂transition ν U X ∂P.toMeasure) = ∫ X in A, f X ∂P.toMeasure := by
  have : Nonempty SobolevField := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hA' : MeasurableSet[MeasurableSpace.comap (restriction U) inferInstance]
      ((Subtype.val : SobolevField → Field) ⁻¹' A) := by
    obtain ⟨B,hB,rfl⟩ := hA
    exact ⟨B,hB,rfl⟩
  have hi : Integrable (fun X : SobolevField => f X.val) ν.toMeasure := by
    obtain ⟨M,hb⟩ := hf.2
    exact Integrable.of_bound (hf.1.comp measurable_subtypeVal).aestronglyMeasurable M
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hb X.val)
  have hm : Measurable (fun X => ∫ Y, f Y ∂transition ν U X) :=
    (hf.eval (R := transition ν U)).1
  rw [← hν, ProbabilityMeasure.toMeasure_map,
    setIntegral_map (regionSigma_le U _ hA) hm.aestronglyMeasurable measurable_subtypeVal.aemeasurable,
    setIntegral_map (regionSigma_le U _ hA) hf.1.aestronglyMeasurable measurable_subtypeVal.aemeasurable]
  refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans
    (setIntegral_condExp (measurable_restriction U).comap_le hi hA')
  filter_upwards [condExp_ae_eq_integral_condDistrib_id (measurable_restriction U) hi] with X hx
  exact (eval_eq ν U hf.1 X.val).trans hx.symm

theorem test_identity {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (U : Set Space) : resamples P U (transition ν U) := by
  intro f hf hb
  have ht : Transition.TestBound f := ⟨hf,hb⟩
  exact ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U) (ht.integrable P.toMeasure)
    (fun _ _ _ => ((ht.eval (R := transition ν U)).integrable P.toMeasure).integrableOn)
    (fun _ hA _ => set_integral hν ht hA) (eval_measurable ν U hf).aestronglyMeasurable

variable [IsMarkovKernel k]

/-- The countably many coordinates of genuine restrictions give one
exceptional set for equality of the entire interior probability measures. -/
theorem law {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (hγ : Measurable γ)
    (hs : ∀ t, ∃ ρ : ProbabilityMeasure SobolevField,
      ρ.toMeasure.map (fun X => observe D X.val) = k t)
    (hc : conditionalLaw P D U γ k) : resamplingLaw P D U γ k (transition ν U) := by
  have hr := test_identity hν U
  exact ⟨inferInstance,output ν U,GlueKernel.ae_interior hγ hc hs (output ν U) hr,hr⟩

/-- Existence for a single law, with arbitrary exterior observations. -/
theorem exists_kernel (hp : FieldLaw P) (hγ : Measurable γ)
    (hs : ∀ t, ∃ ρ : ProbabilityMeasure SobolevField,
      ρ.toMeasure.map (fun X => observe D X.val) = k t)
    (hc : conditionalLaw P D U γ k) :
    ∃ R : Kernel Field Field, resamplingLaw P D U γ k R := by
  obtain ⟨ν,hν⟩ := hp
  exact ⟨transition ν U,law hν hγ hs hc⟩

end QuarticField.TorusResample
end
