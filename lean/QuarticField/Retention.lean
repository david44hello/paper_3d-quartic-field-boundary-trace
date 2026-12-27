-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Consistency

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Transition
open ProbabilityTheory
variable {P : State} {U D : Set Space} {R : Kernel Field Field}
  {γ : TraceMap} {k : InteriorKernel D}

/-- For each exterior event, the resampling law repeats its indicator.
The exceptional set in the product of all raw coordinates may depend on the event. -/
theorem retain_event [IsMarkovKernel R] (h : resamples P U R)
    (B : Set (Inside U)) (hb : MeasurableSet B) :
    ∀ᵐ X ∂P.toMeasure, (R X).map (observe U) B = Measure.dirac (observe U X) B := by
  let S := observe U ⁻¹' B
  have hs : MeasurableSet[regionSigma U] S := ⟨B,hb,rfl⟩
  have hm : MeasurableSet S := regionSigma_le U _ hs
  let f : Field → ℝ := S.indicator (fun _ => 1)
  have hf : TestBound f := by
    refine ⟨measurable_const.indicator hm, 1, ?_⟩
    intro X
    by_cases hx : X ∈ S <;> simp [f,hx]
  have hu : StronglyMeasurable[regionSigma U] f :=
    (measurable_const.indicator hs).stronglyMeasurable
  have he := h f hf.1 hf.2
  rw [condExp_of_stronglyMeasurable (regionSigma_le U) hu (hf.integrable _)] at he
  filter_upwards [he] with X hx
  rw [Measure.map_apply (measurable_observe U) hb]
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  change (∫ Y, S.indicator (1 : Field → ℝ) Y ∂R X) = f X at hx
  rw [integral_indicator_one hm] at hx
  rw [hx, measureReal_def, Measure.dirac_apply' _ hb]
  by_cases hx' : observe U X ∈ B <;> simp [f, S, hx']

/-- With the input sampled on the space of distributions, there is a single
null set for the whole exterior marginal. Every realization works. -/
theorem retain_exterior (h : resamplingLaw P D U γ k R)
    (ν : ProbabilityMeasure SobolevField) (hν : ν.map Subtype.val = P) :
    ∀ᵐ X ∂ν.toMeasure,
      (R X.val).map (observe U) = Measure.dirac (observe U X.val) := by
  have : IsMarkovKernel R := h.1
  let t : ↥(regionTests U) → Test := Subtype.val
  let obs : SobolevField → Inside U := fun X => observe U X.val
  have ho : Measurable obs := (measurable_observe U).comp measurable_subtypeVal
  let K := (R.comap (Subtype.val : SobolevField → Field) measurable_subtypeVal).map (observe U)
  let L := Kernel.deterministic obs ho
  have hk (X : SobolevField) : K X = (R X.val).map (observe U) :=
    Kernel.map_apply _ (measurable_observe U) X
  have hl (X : SobolevField) : L X = Measure.dirac (observe U X.val) :=
    Kernel.deterministic_apply ho X
  have : IsMarkovKernel K := by
    constructor
    intro X
    rw [hk]
    constructor
    rw [Measure.map_apply (measurable_observe U) MeasurableSet.univ,
      preimage_univ, measure_univ]
  obtain ⟨enc,dec,he,hd,recov⟩ := Coordinates.recover t ⟨⟨0,by simp [regionTests]⟩,rfl⟩
  have ek : K.map (dec ∘ enc) = K := by
    apply Coordinates.map_recover t he hd recov
    intro X
    obtain ⟨ρ,hρ⟩ := h.2.1 X.val
    refine ⟨ρ,?_⟩
    rw [hk, ← hρ, Measure.map_map (measurable_observe U) measurable_subtypeVal]
    rfl
  have el : L.map (dec ∘ enc) = L := by
    apply Coordinates.map_recover t he hd recov
    intro X
    refine ⟨⟨Measure.dirac X,inferInstance⟩,?_⟩
    change (Measure.dirac X).map obs = L X
    ext B hb
    rw [hl, Measure.map_apply ho hb, Measure.dirac_apply' _ (ho hb),
      Measure.dirac_apply' _ hb]
    rfl
  have eq : K =ᵐ[ν.toMeasure] L := by
    refine Coordinates.ae_kernel_eq enc dec he hd ek el ?_
    intro B hb
    have ha := retain_event h.2.2.2 B hb
    rw [← hν, ProbabilityMeasure.toMeasure_map] at ha
    filter_upwards [ae_of_ae_map measurable_subtypeVal.aemeasurable ha] with X hx
    rw [hk,hl]
    exact hx
  filter_upwards [eq] with X hx
  rwa [← hk, ← hl]

end Transition

end QuarticField
end
