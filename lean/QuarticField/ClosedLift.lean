-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

/-- Portmanteau for a closed set in the nonnegative real convention
used by the converse criterion for probability measures. -/
private theorem closed_limsup {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q)) {F : Set E} (hF : IsClosed F) :
    limsup (fun n => P n F) atTop ≤ Q F := by
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => P n F) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (P n).apply_le_one F)⟩
  refine (limsup_le_iff (h₂ := hb)).mpr ?_
  intro b hQ
  have hQ' : Q.toMeasure F < (b : ℝ≥0∞) := by
    rwa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe]
  have he := eventually_lt_of_limsup_lt (hl.trans_lt hQ')
  simpa only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe] using he

/-- A weak limit of probability measures carried by a closed subtype
lifts to that subtype, with weak convergence of the original sequence. -/
theorem closed_lift {S : Set E} (hS : IsClosed S) (P : ℕ → ProbabilityMeasure ↥S)
    (Q : ProbabilityMeasure E)
    (h : Tendsto (fun n => (P n).map Subtype.val) atTop (𝓝 Q)) :
    ∃ q : ProbabilityMeasure ↥S, q.map Subtype.val = Q ∧ Tendsto P atTop (𝓝 q) := by
  have full (μ : ProbabilityMeasure ↥S) : μ.map Subtype.val S = 1 := by
    rw [ProbabilityMeasure.map_apply _ measurable_subtypeVal.aemeasurable hS.measurableSet,
      show (Subtype.val : ↥S → E) ⁻¹' S = univ by ext x; simp, ProbabilityMeasure.coeFn_univ]
  have hQ : Q.toMeasure S = 1 := by
    have hu := closed_limsup h hS
    simp only [full, limsup_const] at hu
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      le_antisymm (Q.apply_le_one S) hu, ENNReal.coe_one]
  have he := MeasurableEmbedding.subtypeVal hS.measurableSet
  have hr : Set.range (Subtype.val : ↥S → E) = S := by ext x; simp
  let q : ProbabilityMeasure ↥S :=
    ⟨Q.toMeasure.comap Subtype.val, ⟨by rw [he.comap_apply, Set.image_univ, hr, hQ]⟩⟩
  have hmap : q.map Subtype.val = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Q.toMeasure.comap (Subtype.val : ↥S → E)).map Subtype.val = Q.toMeasure
    rw [he.map_comap, hr]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr ((prob_compl_eq_zero_iff hS.measurableSet).mpr hQ))
  refine ⟨q, hmap, ?_⟩
  rw [← hmap] at h
  apply tendsto_of_forall_isClosed_limsup_le
  intro F hF
  have hA := hS.isClosedMap_subtypeVal F hF
  have hm (μ : ProbabilityMeasure ↥S) : μ.map Subtype.val (Subtype.val '' F) = μ F := by
    rw [ProbabilityMeasure.map_apply _ measurable_subtypeVal.aemeasurable hA.measurableSet,
      Set.preimage_image_eq _ Subtype.val_injective]
  simpa only [hm] using closed_limsup h hA

end QuarticField
end
