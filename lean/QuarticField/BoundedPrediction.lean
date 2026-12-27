-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NetFamily
public import QuarticField.NetRisk
public import QuarticField.LayerIdentity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Inputs

namespace NetRisk
open GridSurface Surface Prediction Threshold

variable {p : Parameters}

theorem risk_estimates (h : PhaseInputs p) (src : Estimates)
    (D : Domain) (hne : (frontier D.val).Nonempty) {R : ℝ}
    (hR : closure D.val ⊆ Metric.closedBall (0 : Space) R) {s : ℕ}
    (hs : 8*(R+1) < (side s:ℝ)) :
    ∃ f : ℕ → Test, DenseOnSurface (frontier D.val) f ∧ RiskEstimates p D s f := by
  have hball := frontier_subset_closure.trans hR
  have hc' : closure D.val ⊆ chart s :=
    hR.trans (Metric.closedBall_subset_ball (by
      linarith [(Nat.cast_nonneg (side s) : (0:ℝ) ≤ _)]))
  have hfr := frontier_subset_closure.trans hc'
  obtain ⟨r,H,hr,hH,tube⟩ := src.tubes D hne
  obtain ⟨c,L,U,k₀,A,M,b,η,hc,_,hU,hk₀,hA,_,hb,hη,geom,rows⟩ :=
    grid_rows h.pair src.exit src.skel h.add (h.gaussian p.mass) (h.small p.mass)
      h.dir h.chart src.lower D.property hne hball hs hr hH tube
  obtain ⟨c₀,f,hc₀,hf,nets⟩ := net_family D hη
  let a := (c₀/64)*η^2/800
  let d := b/η
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := div_pos hb hη
  refine ⟨f,hf,?_⟩
  intro l v t u hv δ hδ
  have hF := (Ramp.admissible_cylinder (fun i => (hv i).2) t u).observable
  obtain ⟨C,hC,func⟩ := LayerIdentity.ramp p D hc' hv t u
  let Z := cost (24*C*U/c) a d ((surfaceMeasure (frontier D.val)).real univ)
  obtain ⟨k,hk,hmax,N,j,hj⟩ :=
    nets (max (max k₀ (A^2)) (max ((8*A/(d*a))^2) (Z/δ)))
  obtain ⟨hk',hA'⟩ := max_le_iff.mp (max_le_iff.mp hmax).1
  obtain ⟨hl,hz⟩ := max_le_iff.mp (max_le_iff.mp hmax).2
  have hcost : Z / k ≤ δ := by
    rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ hδ).mp hz
  have both := rows k hk'
  have cover := NetCover.torus_cover p D.property hball hs hη hk hb.le hc₀ N
    (both.mono fun _ hn => hn.2)
  refine ⟨k,hk,N.d,j,positive_variance N hc₀ hj,?_⟩
  filter_upwards [geom,both,cover,func,sum_masses D.property hfr] with n hn hp hcover hg hm
  obtain ⟨G,hG,hG',lip,he,eq⟩ := hg
  have hrow (i) (hi : masses (frontier D.val) s n i ≠ 0) :=
    (hp.1 i (by_contradiction fun hneg => hi (masses_inactive hneg))).1
  exact (mesh_risk src.bl h.spin N s n hj hF hU.le hC hk ha hd
    (Real.le_sqrt_of_sq_le hA') hl hn.1 hn.2 hrow hcover.1 hcover.2.2 hm G hG hG' lip he eq).trans hcost

theorem interior (h : PhaseInputs p) (heat : Heat.LineEstimate) (src : Estimates) :
    InteriorLaws p := by
  apply interior_laws_of_risk h heat
  intro D hne
  obtain ⟨R,hR⟩ := D.property.2.closure.subset_closedBall (0 : Space)
  filter_upwards [ref_tendsto.eventually (eventually_gt_atTop (8*(R+1)))] with j hj
  exact risk_estimates h src D hne hR hj

end NetRisk

/-- Theorems 1.1 and 7.1 under the named outside estimates. The
specification, its consistency and the trace-conditioned laws are
constructed here for all real masses and external fields. -/
theorem bounded_and_phase_from_estimates {p : Parameters} (inputs : PhaseInputs p)
    (ghs : GHS p) (hm : InteriorMean p) (heat : Heat.LineEstimate)
    (src : NetRisk.Estimates) :
    ∃ K, BoundedMarkov p K ∧ PhaseBoundary p K :=
  inputs.bounded_and_phase ghs hm (NetRisk.interior inputs heat src)

theorem from_localized (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (localize : ∀ p K, CommonLaws p K → SoftOrder.LocalizedTests p K) : MainResults := by
  intro p
  have h := inputs p
  obtain ⟨K,hK⟩ := h.specification (NetRisk.interior h heat src)
  exact ⟨K,h.bounded_of_common (ghs p) (hm p) hK,h.phase_of_common hK,
    h.unbounded_of_common hK (localize p K hK)⟩

end QuarticField
end
