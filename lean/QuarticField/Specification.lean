-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ReferenceResample
public import QuarticField.CollarMoment
public import QuarticField.GrowingLimit
public import QuarticField.TraceKernel
public import QuarticField.PairMeasurable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory Threshold CommonTrace

variable {p : Parameters}

theorem Collar.read_all (h : PhaseInputs p)
    (D : Domain) (f : Test) : Recover D p f := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space)
  let U := Metric.ball (0 : Space) (R+1)
  have hf : f ∈ regionTests U := hR.trans (Metric.closedBall_subset_ball (lt_add_one _))
  obtain ⟨j,⟨Q,T,hq,ht,he⟩,hs⟩ := ((ReferencePair.reference_tilt h.bound h.chart h.modes).and
    (ref_tendsto.eventually (eventually_gt_atTop (2*(R+1))))).exists
  have enc : Encloses U (refIndex j) :=
    ⟨0,Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hac : T.toMeasure ≪ Q.toMeasure := by rw [he]; exact tilted_absolutelyContinuous _ _
  obtain ⟨_,_,hrow⟩ := CollarMoment.ball h.bound hq (R+1)
  exact recover (uniform_densities h.spin h.comparison) Metric.isOpen_ball Metric.isBounded_ball
    enc ht hac hq.2.1 hf hrow D

/-- Remaining bounded-domain construction. The interior kernel must
give the exterior conditional law for all enclosing references and box
limits. Neither a gluing map nor a resampling kernel is required here. -/
def InteriorLaws (p : Parameters) :=
  ∃ s₀ : ℕ,
    ∀ D : Domain, ∃ (γ : TraceMap) (k : InteriorKernel D.val),
      SharpTrace D.val (family p D s₀) γ ∧ validFor p D s₀ γ k

namespace PhaseInputs

/-- Preserve the prescribed trace and interior kernel when adding
resampling transitions. Exceptional sets may depend on the domain. -/
theorem assemble (h : PhaseInputs p) {s₀ : ℕ}
    (γ : Domain → TraceMap) (k : ∀ D : Domain, InteriorKernel D.val)
    (tr₀ : ∀ D : Domain, SharpTrace D.val (family p D s₀) (γ D))
    (hk₀ : ∀ D : Domain, validFor p D s₀ (γ D) (k D)) :
    ∃ K, CommonLaws p K ∧ K.trace = γ ∧ K.inside = k := by
  obtain ⟨M,hm⟩ := (ReferencePair.reference_laws h.bound h.chart h.modes).cofinal
  let N := max M s₀
  have hN (s) (hs : N ≤ s) := hm s ((le_max_left _ _).trans hs)
  have tr (D) : SharpTrace D.val (family p D N) (γ D) := by
    refine sharpTrace_mono ?_ (tr₀ D)
    exact union_subset_union (union_subset_union (fun P hp => by
      obtain ⟨s,hs,hp⟩ := hp
      exact ⟨s,(le_max_right _ _).trans hs,hp⟩) Subset.rfl) Subset.rfl
  have hk (D) : validFor p D N (γ D) (k D) :=
    ⟨(hk₀ D).1,(hk₀ D).2.1,fun s hs => (hk₀ D).2.2.1 s ((le_max_right _ _).trans hs),
      (hk₀ D).2.2.2⟩
  have outer (D : Domain) (P : State) (hp : BoxLimit p P) : ReadFrom P (exterior D.val) (γ D) :=
    ((tr D).2.1 P (Or.inl (Or.inr hp))).2
  choose R hr using fun D => box_resample (tr D).1 (hk D) (outer D) (Collar.read_all h D)
  choose T ht using fun (s : ℕ) (D : Domain) => reference_resample (tr D).1 (hk D) s
  let K : Specification := ⟨γ,k,R,T⟩
  refine ⟨K,Transition.common (K := K) hN tr (fun D => (hk D).1)
    (fun D => (hk D).2.1) ?_ hr,rfl,rfl⟩
  intro D s hs he P hp
  have hm : P ∈ family p D N := Or.inl (Or.inl ⟨s,hs,he,hp⟩)
  exact ⟨read_periodic (tr D) hm he,ht s D hs he P hp⟩

theorem specification (h : PhaseInputs p) (interior : InteriorLaws p) :
    ∃ K, CommonLaws p K := by
  obtain ⟨s₀,h₀⟩ := interior
  choose γ k tr₀ hk₀ using h₀
  obtain ⟨K,hK,_⟩ := h.assemble γ k tr₀ hk₀
  exact ⟨K,hK⟩

theorem bounded_and_phase (h : PhaseInputs p)
    (ghs : Inputs.GHS p) (hm : Inputs.InteriorMean p) (interior : InteriorLaws p) :
    ∃ K, BoundedMarkov p K ∧ PhaseBoundary p K := by
  obtain ⟨K,hK⟩ := h.specification interior
  exact ⟨K,h.bounded_of_common ghs hm hK,h.phase_of_common hK⟩

/-- The divergent lower integral in the critical conclusion is the
integral of a measurable nonnegative function of displacement. -/
theorem measurable_decay (h : PhaseInputs p) {K : Specification} (common : CommonLaws p K)
    (h0 : p.field = 0) (hc : p.mass = criticalMass p) {P : State} (hp : DLR p K P)
    {f g : Test} (hf : UnitSmear f) (hg : UnitSmear g) :
    Measurable (QuarticField.pair P f g) ∧ (∀ z, 0 ≤ QuarticField.pair P f g z) ∧
      (∫⁻ z, ENNReal.ofReal (QuarticField.pair P f g z)) = ⊤ := by
  have hd := ((h.phase_of_common common).2.2.2 h0).2.2 hc P hp
  exact ⟨pair_measurable hp.1.1 f g,(hd.2 f g hf hg).2.2⟩

end PhaseInputs

end QuarticField
end
