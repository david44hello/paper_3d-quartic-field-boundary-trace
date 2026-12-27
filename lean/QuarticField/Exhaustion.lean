-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchCompact
public import QuarticField.PhaseBoundary
public import QuarticField.TightComparison
public import QuarticField.MixtureField

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Threshold

/-- Existence of a full reference limit on every sufficiently large
dyadic torus. -/
def References (p : Parameters) := ∀ᶠ k in atTop, ∃ T, Reference p (refIndex k) T

theorem CommonLaws.references {p : Parameters} {K : Specification}
    (common : CommonLaws p K) : References p := by
  obtain ⟨N,href,_⟩ := common
  filter_upwards [ref_tendsto.eventually (eventually_ge_atTop (side N : ℝ))] with k hk
  have hs : side N ≤ side (refIndex k) := by exact_mod_cast hk
  have he : side (refIndex k) = 2 ^ (k+1) := by exact_mod_cast ref_side k
  exact (href _ (by unfold side at hs; omega) ⟨k+1,he⟩).exists

namespace Patch
open TopologicalSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000
variable {p : Parameters} {n r : ℕ → ℕ} {P : ℕ → State}

/-- Tightness of arbitrary admissible mixtures, including mixtures with
nonconstant data on cubes away from the origin. -/
theorem mixtures (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) {B : ℕ → Finset Site} (hn : Exhausts n B)
    (hp : ∀ j, Mixture p (n j) (B j) (P j)) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q := by
  refine subseq (fun j => (hp j).fieldLaw) (fun d => ?_)
  exact TightComparison.mixtures spin fixed refs hn hp d (reader d) (reader_meas d)
    (reader_limit d)

theorem mixture_compact (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) : Mesh.MixtureCompact p := by
  intro n r P hn hr hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (eventually_gt_atTop 0))
  let b := fun i => i+N
  have hb : Tendsto b atTop atTop := tendsto_add_atTop_nat N
  have hpos : ∀ j, 0 < (r ∘ b) j := fun j => hN _ (Nat.le_add_left _ _)
  obtain ⟨Q,σ,hσ,hw⟩ := mixtures spin fixed refs
    (Mesh.cube_exhausts (hn.comp hb) (hr.comp hb) hpos) (P := P ∘ b) (fun j => hp (b j))
  exact ⟨Q,b ∘ σ,(strictMono_id.add_const N).comp hσ,hw⟩

theorem cluster (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) : ReferenceCluster p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp refs
  let b := fun i => i+N
  have hb : Tendsto b atTop atTop := tendsto_add_atTop_nat N
  choose T hT using fun j : ℕ => hN (b j) (Nat.le_add_left _ _)
  have ht : Tight T := fun d => TightComparison.references spin fixed
    (sides := refIndex ∘ b) (ref_tendsto.comp hb) (Eventually.of_forall hT)
    d (reader d) (reader_meas d)
  obtain ⟨Q,σ,hσ,hw⟩ := subseq (fun j => (hT j).2.1) ht
  exact ⟨b ∘ σ,T ∘ σ,Q,hb.comp hσ.tendsto_atTop,Eventually.of_forall (fun j => hT (σ j)),hw⟩

end Patch

namespace PhaseInputs
open Inputs
variable {p : Parameters} {K : Specification}

/-- Theorem 1.1 follows from the common conditional laws and the named
estimates, without separate compactness or approximation assumptions. -/
theorem bounded_of_common (h : PhaseInputs p) (ghs : GHS p) (hm : InteriorMean p)
    (common : CommonLaws p K) : BoundedMarkov p K :=
  h.bounded ghs hm common (Patch.mixture_compact h.spin h.comparison common.references)

/-- Theorem 7.1 given the common conditional laws and the named estimates. -/
theorem phase_of_common (h : PhaseInputs p) (common : CommonLaws p K) :
    PhaseBoundary p K :=
  h.phase common (Patch.mixture_compact h.spin h.comparison common.references)
    (Patch.cluster h.spin h.comparison common.references)

/-- Theorem 9.1 also requires the localized tests on the unbounded domain. -/
theorem unbounded_of_common (h : PhaseInputs p) (common : CommonLaws p K)
    (pred : SoftOrder.LocalizedTests p K) : UnboundedMarkov p K :=
  h.unbounded common (Patch.mixture_compact h.spin h.comparison common.references) pred

end PhaseInputs

end QuarticField
end
