-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Inputs Threshold GridSurface

namespace GridEquilibrium

/-- Choose the scale from the area and moment estimates. The resulting
finite list is independent of the observable. All its supports are in
the prescribed ball, including the zero tests for discarded coordinates. -/
theorem local_averages {p : Parameters} (h : PhaseInputs p) (src : NetRisk.Estimates)
    (equilibrium : FibreEquilibrium) : GridPatch.LocalAverages p := by
  intro E R _hR hne
  obtain ⟨r,hr⟩ := E.property.2.closure.subset_closedBall (0 : Space)
  have hfr := frontier_subset_closure.trans hr
  obtain ⟨δ,C,hδ,hC,tube⟩ := src.tubes E hne
  filter_upwards [ref_tendsto.eventually (eventually_gt_atTop (8*(r+1)))] with j hs
  have hchart : frontier E.val ⊆ chart (refIndex j) :=
    hfr.trans (Metric.closedBall_subset_ball (by
      linarith [(Nat.cast_nonneg (side (refIndex j)) : (0:ℝ) ≤ _)]))
  obtain ⟨c,L,U,A,b,η,c₀,T,K,_,_,_,_,_,_,_,hc,_,hK,ha,hd,scale⟩ :=
    GridScale.choose_scale h.spin h.pair src.exit src.skel h.add (h.gaussian p.mass)
      (h.small p.mass) h.dir h.chart src.lower E.property hne hfr hs hδ hC tube
  intro M
  obtain ⟨k,hk,N,small,_,ready⟩ := scale M
  obtain ⟨n,hn⟩ := ready.exists
  refine ⟨N.d,MaskLift.masked (NetCutoff.retained R N) N.b,
    MaskLift.net_admits hchart N hc (hn.geometry R).retained
      (L := lipCost M ((surfaceMeasure (frontier E.val)).real univ)
        (GridCutBounds.a c₀ η) (GridCutBounds.d b η)) ?_⟩
  filter_upwards [ready] with m hm
  exact normalized equilibrium src.bl h.spin M ha hd (zero_lt_one.trans_le hk) hK.le hm small

end GridEquilibrium

/-- The common bounded-domain kernel works simultaneously for the
bounded and phase claims, and both extremal laws have the spatial
Markov property on every regular open set. All analytic inputs are explicit. -/
theorem main_from_estimates (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (equilibrium : FibreEquilibrium) : MainResults :=
  from_local_averages inputs ghs hm heat src
    (fun p => GridEquilibrium.local_averages (inputs p) src equilibrium)

end QuarticField
end
