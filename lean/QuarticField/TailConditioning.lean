-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal

namespace QuarticField

/-- A separate almost sure exterior representative may be used for each domain. -/
def TailEvent (P : State) (E : Set Field) : Prop :=
  ∀ D : Domain, MeasurableSet[eventuallyMeasurableSpace
    (regionSigma (exterior D.val)) (ae P.toMeasure)] E

variable {P : State} {E : Set Field} {p : Parameters} {K : Specification}

theorem TailEvent.nullMeasurableSet (h : TailEvent P E) : NullMeasurableSet E P.toMeasure := by
  have hD : BoundedDomain ∅ := by simp [BoundedDomain, Regular]
  obtain ⟨B, hB, hEB⟩ := h ⟨∅, hD⟩
  exact ⟨B, regionSigma_le _ _ hB, hEB⟩

/-- The normalized restriction of a field law to a positive probability event. -/
def conditionState (P : State) (E : Set Field) (hpos : 0 < P.toMeasure E) : State :=
  ⟨ProbabilityTheory.cond P.toMeasure E, cond_isProbabilityMeasure hpos.ne'⟩

theorem conditionState_toMeasure (hpos : 0 < P.toMeasure E) :
    (conditionState P E hpos).toMeasure = ProbabilityTheory.cond P.toMeasure E := rfl

theorem conditionState_ac (hpos : 0 < P.toMeasure E) :
    (conditionState P E hpos).toMeasure ≪ P.toMeasure :=
  cond_absolutelyContinuous

private theorem map_cond_preimage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Field} (hf : Measurable f) (hE : NullMeasurableSet E (μ.map f)) :
    (ProbabilityTheory.cond μ (f ⁻¹' E)).map f = ProbabilityTheory.cond (μ.map f) E := by
  ext A hA
  rw [Measure.map_apply hf hA, cond_apply' (hf hA), cond_apply' hA,
    Measure.map_apply₀ hf.aemeasurable hE,
    Measure.map_apply₀ hf.aemeasurable (hE.inter hA.nullMeasurableSet)]
  rfl

/-- Lift the conditioning event to the probability space of Sobolev fields.
No measurability of the image of the subtype is required. -/
theorem FieldLaw.condition (hP : FieldLaw P) (hE : NullMeasurableSet E P.toMeasure)
    (hpos : 0 < P.toMeasure E) : FieldLaw (conditionState P E hpos) := by
  obtain ⟨ν, rfl⟩ := hP
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply₀ measurable_subtypeVal.aemeasurable hE]
    at hpos
  refine ⟨⟨_, cond_isProbabilityMeasure hpos.ne'⟩, ?_⟩
  exact ProbabilityMeasure.toMeasure_injective (map_cond_preimage measurable_subtypeVal hE)

theorem LocallyNormal.condition (hP : LocallyNormal p P)
    (hE : NullMeasurableSet E P.toMeasure) (hpos : 0 < P.toMeasure E) :
    LocallyNormal p (conditionState P E hpos) := by
  refine ⟨hP.1.condition hE hpos, ?_⟩
  intro U ho hb
  obtain ⟨s, T, hs, hT, hac⟩ := hP.2 U ho hb
  exact ⟨s, T, hs, hT, ((conditionState_ac hpos).map (measurable_observe U)).trans hac⟩

/-- Test the old conditional expectation on the intersection of the test
event with a measurable representative of the conditioning event. -/
theorem condExp_conditionState {U : Set Space}
    (hE : MeasurableSet[eventuallyMeasurableSpace (regionSigma U) (ae P.toMeasure)] E)
    (hpos : 0 < P.toMeasure E) {f : Field → ℝ} (hf : Integrable f P.toMeasure) :
    P.toMeasure[f | regionSigma U] =ᵐ[(conditionState P E hpos).toMeasure]
      (conditionState P E hpos).toMeasure[f | regionSigma U] := by
  have hm := regionSigma_le U
  obtain ⟨B, hB, hEB⟩ := hE
  have hi {g : Field → ℝ} (hg : Integrable g P.toMeasure) :
      Integrable g (conditionState P E hpos).toMeasure :=
    hg.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hi hf)
    (fun _ _ _ => (hi integrable_condExp).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro A hA _
  rw [conditionState_toMeasure, ProbabilityTheory.cond, Measure.restrict_smul,
    integral_smul_measure, integral_smul_measure, Measure.restrict_congr_set hEB,
    Measure.restrict_restrict (hm _ hA), setIntegral_condExp hm hf (hA.inter hB)]

theorem conditionalLaw.condition {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    (hP : conditionalLaw P D U γ k)
    (hE : MeasurableSet[eventuallyMeasurableSpace (regionSigma U) (ae P.toMeasure)] E)
    (hpos : 0 < P.toMeasure E) : conditionalLaw (conditionState P E hpos) D U γ k := by
  intro A hA
  exact ((conditionState_ac hpos).ae_eq (hP A hA)).trans
    (condExp_conditionState hE hpos
      ((integrable_const _).indicator (measurable_observe D hA)))

/-- Section 7. Conditioning on a positive tail event preserves the same specification. -/
theorem DLR.condition (hP : DLR p K P) (hE : TailEvent P E) (hpos : 0 < P.toMeasure E) :
    DLR p K (conditionState P E hpos) :=
  ⟨hP.1.condition hE.nullMeasurableSet hpos, fun D => (hP.2 D).condition (hE D) hpos⟩

/-- Almost sure invariance for each fixed translation suffices. -/
theorem Invariant.condition (hP : Invariant P) (hE : NullMeasurableSet E P.toMeasure)
    (hshift : ∀ z, translateField z ⁻¹' E =ᵐ[P.toMeasure] E)
    (hpos : 0 < P.toMeasure E) : Invariant (conditionState P E hpos) := by
  intro z
  have hz : P.toMeasure.map (translateField z) = P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hP z)
  have heq : ProbabilityTheory.cond P.toMeasure (translateField z ⁻¹' E) =
      ProbabilityTheory.cond P.toMeasure E := by
    unfold ProbabilityTheory.cond
    rw [measure_congr (hshift z), Measure.restrict_congr_set (hshift z)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, conditionState_toMeasure, ← heq,
    map_cond_preimage (measurable_translateField z) (by rw [hz]; exact hE), hz, heq]

/-- Apply with either open half-line to condition on the sign of the invariant
projection in Section 7. Only the chosen sign needs positive probability. -/
theorem DLR.condition_invariant_preimage (hP : DLR p K P) (hi : Invariant P)
    {Y : Field → ℝ} (hY : ∀ D : Domain,
      AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure)
    (hshift : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y)
    {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < P.toMeasure (Y ⁻¹' S)) :
    DLR p K (conditionState P (Y ⁻¹' S) hpos) ∧ Invariant (conditionState P (Y ⁻¹' S) hpos) := by
  have hE : TailEvent P (Y ⁻¹' S) := by
    intro D
    obtain ⟨v, hv, heq⟩ := hY D
    refine ⟨v ⁻¹' S, hv.measurable hS, ?_⟩
    filter_upwards [heq] with X hX
    simp only [mem_preimage, hX]
  refine ⟨hP.condition hE hpos, hi.condition hE.nullMeasurableSet ?_ hpos⟩
  intro z
  filter_upwards [hshift z] with X hX
  change Y (translateField z X) = Y X at hX
  simp only [mem_preimage, hX]

end QuarticField
end
