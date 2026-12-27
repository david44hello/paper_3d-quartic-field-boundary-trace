-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.KernelSampling
public import QuarticField.Specification

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace PhaseInputs
open CommonTrace Threshold
variable {p : Parameters}

/-- A single reference chart for a bounded domain yields the sharp
trace on the entire family. There is no field-dependent choice of
the one-sided approximating tests. -/
theorem trace (h : PhaseInputs p) (heat : Heat.LineEstimate) (D : Domain) (N : ℕ) :
    ∃ γ : TraceMap, SharpTrace D.val (family p D N) γ ∧
      ∀ t ≥ N, Encloses D.val t → ∀ P, Reference p t P →
        ReadFrom P (periodicExterior t D.val) γ := by
  obtain ⟨r,hr⟩ := D.property.2.closure.subset_closedBall (0 : Space)
  let K := Metric.closedBall (0 : Space) (r+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have halo := hr.trans (Metric.closedBall_subset_ball (lt_add_one r))
  obtain ⟨j,⟨Q,_,hq,_,_⟩,hs⟩ := ((ReferencePair.reference_tilt h.bound h.chart h.modes).and
    (ref_tendsto.eventually (eventually_gt_atTop (4*(r+1))))).exists
  have hw : frontier D.val ⊆ interior K :=
    frontier_subset_closure.trans (halo.trans Metric.ball_subset_interior_closedBall)
  have hc : K ⊆ QuarticField.chart (refIndex j) :=
    Metric.closedBall_subset_ball (by linarith)
  have he : Encloses D.val (refIndex j) :=
    ⟨0,halo.trans (Metric.ball_subset_closedBall.trans hc)⟩
  have small (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      dist x y < (side (refIndex j):ℝ)/2 := by
    have hxy := dist_triangle_right x y (0:Space)
    linarith only [hs,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,hxy]
  exact shared (Heat.sampling heat hk hc small) hk D N hw he h.spin h.comparison
    (ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison)
    h.chart (h.gaussian p.mass) h.pair hq

/-- Only the identification of the trace-conditioned interior kernel
with the exterior conditional laws remains in the bounded-domain step. -/
def Identification (p : Parameters) : Prop :=
  ∃ N : ℕ, ∀ D : Domain, ∀ γ : TraceMap, SharpTrace D.val (family p D N) γ →
    ∃ k : InteriorKernel D.val, validFor p D N γ k

theorem interior_laws (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (idn : Identification p) : InteriorLaws p := by
  obtain ⟨N,hk⟩ := idn
  refine ⟨N,fun D => ?_⟩
  obtain ⟨γ,hγ,_⟩ := h.trace heat D N
  obtain ⟨k,hv⟩ := hk D γ hγ
  exact ⟨γ,k,hγ,hv⟩

end PhaseInputs

end QuarticField
end
