-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Spatial
public import QuarticField.KernelVersions
public import QuarticField.Convexity
public import QuarticField.FixedSide
public import QuarticField.Deterministic
public import QuarticField.EndpointMove
public import QuarticField.EndpointFlip
public import QuarticField.EndpointMeans

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Inputs

/-- Proposition 8.1 for a specification with the bounded-domain and phase
conclusions. No hypothesis on unbounded domains is needed. -/
theorem PhaseInputs.extremal_states {p : Parameters} {K : Specification} (h : PhaseInputs p)
    (bounded : BoundedMarkov p K) (phase : PhaseBoundary p K) : ExtremalStates p K := by
  have hK := bounded.1
  have tight := Patch.mixture_compact h.spin h.comparison hK.references
  have compact := tight.box
  obtain ⟨lo,hi,he,hl,hh,hap⟩ :=
    Mesh.extremal h.spin (Mesh.interior_approx h.spin h.comparison hK compact)
      (compact.clusters h.spin h.comparison hK)
  have inv := he.invariant hap h.spin h.comparison hK
  exact ⟨gibbsConvex_of_common hK bounded.2.1 bounded.2.2.2.1,
    Patch.gibbs_compact h.spin h.comparison hK,
    fun _ => Mesh.deterministic h.spin h.comparison hK tight,
    lo,hi,he,inv.1,inv.2,hl,hh,hap,
    fun h0 => he.opposite inv.2 (hap.neg h0) h.chart bounded phase h0⟩

/-- At a single parameter, the very same specification gives all
three conclusions, the comparison of versions, the fixed-side
subsequence assertion of Proposition 5.1 and Proposition 8.1. -/
theorem results_at {p : Parameters} (h : PhaseInputs p) (ghs : GHS p)
    (hm : InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (equilibrium : FibreEquilibrium) :
    ∃ K, BoundedMarkov p K ∧ PhaseBoundary p K ∧ UnboundedMarkov p K ∧
      (∃ s₀, KernelVersions.Context p K s₀ ∧
        ∀ D : Domain, ∀ k : InteriorKernel D.val,
          KernelVersions.Version p D s₀ (K.trace D) k →
          KernelVersions.CommonEq p D s₀ (K.trace D) k (K.inside D)) ∧
      FixedSideLaws p K ∧ ExtremalStates p K ∧ (∀ P, CutBoxLimit p P ↔ DLR p K P) := by
  obtain ⟨K,hK,hs⟩ := NetRisk.fixed_sides h heat src
  have bounded := h.bounded_of_common ghs hm hK
  have loc := GridEquilibrium.local_averages h src equilibrium
  have tests := GridPatch.localized h heat hK (GridPatch.finite_localization h heat
    (GridPatch.of_averages h src loc))
  have hu := h.unbounded_of_common hK tests
  obtain ⟨N,hN⟩ := KernelVersions.of_bounded bounded
  have phase := h.phase_of_common hK
  exact ⟨K,bounded,phase,hu,⟨N,hN,fun _ _ hk => hN.unique hk⟩,hs,
    h.extremal_states bounded phase,fun _ => cutBoxLimit_iff_dlr h.spin h.comparison hK⟩

end QuarticField
end
