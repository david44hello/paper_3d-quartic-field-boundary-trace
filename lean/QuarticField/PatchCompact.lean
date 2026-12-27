-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchMeasure
public import QuarticField.ProductTight
public import QuarticField.ClosedLift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Patch
open TopologicalSpace
open scoped ENNReal
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

private theorem complete_dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (E →L[ℝ] ℝ) := by infer_instance

scoped instance dualComplete (d : ℕ) : CompleteSpace (Dual d) :=
  complete_dual (E := ↥(space d))

private theorem polish_dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology (E →L[ℝ] ℝ)] : PolishSpace (E →L[ℝ] ℝ) := by infer_instance

scoped instance dualPolish (d : ℕ) : PolishSpace (Dual d) :=
  polish_dual (E := ↥(space d))

def projected (d : ℕ) (X : Field) := reader d (observe (region d) X)
theorem projected_meas (d : ℕ) : Measurable (projected d) :=
  (reader_meas d).comp (measurable_observe _)

def Tight (P : ℕ → State) :=
  ∀ d (ε : ℝ≥0∞), 0 < ε → ∃ K : Set (Dual d), IsCompact K ∧
    ∀ᶠ n in atTop, (P n).toMeasure (projected d ⁻¹' Kᶜ) ≤ ε

def encoded (ν : ProbabilityMeasure SobolevField) : ProbabilityMeasure ↥compatible :=
  ν.map encode

theorem read_mass (ν : ProbabilityMeasure SobolevField) (d : ℕ)
    {K : Set (Dual d)} (hk : MeasurableSet K) :
    ((encoded ν).map Subtype.val).toMeasure ((fun x : Profiles => x d) ⁻¹' K) =
      (ν.map Subtype.val).toMeasure (projected d ⁻¹' K) := by
  have hm : MeasurableSet ((fun x : Profiles => x d) ⁻¹' K) := measurable_pi_apply d hk
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtypeVal hm,
    encoded,ProbabilityMeasure.toMeasure_map,Measure.map_apply encode_meas
      (measurable_subtypeVal hm), ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtypeVal (projected_meas d hk)]
  apply congrArg ν.toMeasure
  ext X
  simp only [mem_preimage,projected,reader_eq,encode,profile]

/-- Tightness of each local dual coordinate is sufficient for local weak
subsequential compactness. Compatibility survives the weak limit because
it defines a closed subspace of the countable product. -/
theorem subseq {P : ℕ → State} (hl : ∀ n, FieldLaw (P n)) (ht : Tight P) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q := by
  choose ν hν using hl
  let A := fun n => encoded (ν n)
  have tight : ProductTight.EventuallyTight (fun n => (A n).map Subtype.val) := by
    intro d ε he
    obtain ⟨K,hK,h⟩ := ht d ε he
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with n hn
    rw [show A n = encoded (ν n) from rfl, read_mass (ν n) d hK.measurableSet.compl,hν]
    exact hn
  obtain ⟨Q,σ,hσ,hq⟩ := ProductTight.subseq tight
  obtain ⟨q,_,lim⟩ := closed_lift closed (A ∘ σ) Q hq
  refine ⟨state q,σ,hσ,?_⟩
  have eq : (fun i => state ((A ∘ σ) i)) = P ∘ σ :=
    funext fun i => (state_encode (ν (σ i))).trans (hν _)
  exact eq ▸ weak lim

end Patch

end QuarticField
end
