-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchSpace
public import QuarticField.ReadDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Patch
open TopologicalSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

scoped instance dualMeas (d : ℕ) : MeasurableSpace (Dual d) := borel _
scoped instance dualBorel (d : ℕ) : BorelSpace (Dual d) := ⟨rfl⟩

def region (d : ℕ) := Metric.ball (0 : Space) ((d : ℝ) + 1)

/-- Read a whole local dual coordinate from the surrounding open ball.
The extension off the set of genuine distributions is only measurable. -/
theorem has_reader (d : ℕ) :
    ∃ G : Inside (region d) → Dual d, Measurable G ∧
      ∀ X : SobolevField, G (observe (region d) X.val) = read d X := by
  have : SecondCountableTopology Jet := Coordinates.secondCountable_jet
  let f : SobolevField → Inside (region d) := fun X => observe (region d) X.val
  refine exists_dual_read (F := read d) f ?_
  intro v
  obtain ⟨t,rfl⟩ := entry_surjective d v
  simp only [read_entry]
  have ht : t.val ∈ regionTests (region d) :=
    Subset.trans (mem_tests.mp t.property) (Metric.closedBall_subset_ball (lt_add_one _))
  have hm : Measurable[MeasurableSpace.comap f inferInstance] f := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨t.val,ht⟩ : ↥(regionTests (region d)))).comp hm

def reader (d : ℕ) := (has_reader d).choose
theorem reader_meas (d : ℕ) : Measurable (reader d) := (has_reader d).choose_spec.1
theorem reader_eq (d : ℕ) (X : SobolevField) :
    reader d (observe (region d) X.val) = read d X := (has_reader d).choose_spec.2 X

theorem reader_limit (d : ℕ) (X : ℕ → Field) (Y : Field)
    (hx : ∀ j, LocallyHMinus3 (X j)) (hy : LocallyHMinus3 Y)
    (hl : LocalConvergence X Y) :
    Tendsto (fun j => reader d (observe (region d) (X j))) atTop
      (𝓝 (reader d (observe (region d) Y))) := by
  have eq (j) := reader_eq d ⟨X j,hx j⟩
  simp only [eq,reader_eq d ⟨Y,hy⟩]
  exact (convergence (fun j => ⟨X j,hx j⟩) ⟨Y,hy⟩).mp hl d

theorem profile_meas : Measurable profile := by
  apply Measurable.of_eval
  intro d
  have hm := (reader_meas d).comp ((measurable_observe (region d)).comp
    (measurable_subtypeVal (p := LocallyHMinus3)))
  simpa only [Function.comp_def,reader_eq,profile] using hm

theorem encode_meas : Measurable encode := profile_meas.subtype_mk

theorem field_meas : Measurable (fun a : ↥compatible => (decode a).val) := by
  apply Measurable.of_eval
  intro f
  exact ((evaluate_continuous f).comp continuous_subtypeVal).measurable

theorem decode_meas : Measurable decode := field_meas.subtype_mk

/-- Pushforward of a law on the closed subspace of compatible local
functionals. -/
def state (μ : ProbabilityMeasure ↥compatible) : State :=
  μ.map (fun a => (decode a).val)

theorem state_law (μ : ProbabilityMeasure ↥compatible) : FieldLaw (state μ) := by
  refine ⟨μ.map decode,?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtypeVal decode_meas]
  rfl

theorem state_encode (ν : ProbabilityMeasure SobolevField) :
    state (ν.map encode) = ν.map Subtype.val := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold state
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map field_meas encode_meas]
  simp only [Function.comp_def,decode_encode,ProbabilityMeasure.toMeasure_map]

theorem weak {μ : ℕ → ProbabilityMeasure ↥compatible} {ν : ProbabilityMeasure ↥compatible}
    (h : Tendsto μ atTop (𝓝 ν)) : LocalWeak (fun n => state (μ n)) (state ν) := by
  refine ⟨state_law ν,fun _ => state_law _,?_⟩
  intro F hf
  obtain ⟨C,hC⟩ := hf.2.1
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun a => F (decode a).val)
    (decode_continuous hf) C (fun a => by rw [Real.norm_eq_abs]; exact hC _)
  have he (ρ : ProbabilityMeasure ↥compatible) :
      (∫ X, F X ∂(state ρ).toMeasure) = (∫ a, g a ∂ρ.toMeasure) := by
    rw [state,ProbabilityMeasure.toMeasure_map,integral_map field_meas.aemeasurable
      hf.1.aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g

end Patch

end QuarticField
end
