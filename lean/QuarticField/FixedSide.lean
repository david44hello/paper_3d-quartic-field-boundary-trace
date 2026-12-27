-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BoundedPrediction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Classical Topology NNReal
namespace QuarticField

/-- A subsequential limit at one fixed even side. Neither a dyadic side
nor convergence of the full mesh sequence is required. -/
def FixedSideLimit (p : Parameters) (t : ℕ) (P : State) : Prop :=
  ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ LocalWeak (fun j => torusState p (a j) t) P

namespace Prediction
open CommonTrace ExteriorTests

variable {p : Parameters} {D : Domain} {s t : ℕ} {P T : State} {γ : TraceMap}
  {W : Set Space} {a : ℕ → ℕ}

/-- Enlarge the family before choosing the version of the trace. A version
chosen only almost surely on the original family need not work elsewhere. -/
def enlarged (p : Parameters) (D : Domain) : Set State :=
  family p D 0 ∪ {P | ∃ t, Encloses D.val t ∧ FixedSideLimit p t P}

/-- The two finite laws use the same mesh. The smaller side can be either
one. The same comparison of local tests passes to the weak limits. -/
theorem selected_comparison (h : PhaseInputs p) (hs : Encloses W s)
    (ht : Encloses W t) (ref : Reference p s T) (ha : Tendsto a atTop atTop)
    (hp : LocalWeak (fun j => torusState p (a j) t) P) :
    ∃ C : ℝ≥0, ComparisonAt (fun j => torusState p (a j) t)
      (fun j => torusState p (a j) s) W C ∧ marginal P W ≤ C • marginal T W := by
  obtain ⟨C,hC,cmp⟩ := compare_tori h.spin h.comparison hs ht
  refine ⟨⟨C,hC⟩,fun ε he => ha.eventually (cmp ε he),?_⟩
  apply DensityPass.marginal_le_of_cylinders hp (ref.2.subseq ha)
  intro I g hg ε he
  filter_upwards [ha.eventually (cmp ε he)] with j hj
  exact hj _ (DensityPass.cylinderTest_measurable I g)
    (fun _ => ⟨NNReal.coe_nonneg _,by exact_mod_cast hg _⟩)

theorem enlarged_near (h : PhaseInputs p) (enc : Encloses D.val s) (ref : Reference p s T)
    (hp : P ∈ enlarged p D) :
    ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧ marginal P W ≪ marginal T W := by
  rcases hp with hp | ⟨t,et,a,ha,hl⟩
  · exact near_reference (uniform_densities h.spin h.comparison)
      (ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison) enc ref hp
  obtain ⟨W,ho,_,hs,hs',ht'⟩ := two_charts enc et
  obtain ⟨C,_,hle⟩ := selected_comparison h hs' ht' ref ha hl
  exact ⟨W,ho,hs,(Measure.absolutelyContinuous_of_le hle).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left C)⟩

/-- Test the lattice screening identity along the selected mesh sequence.
The exterior tests avoid all translates at the actual period t. -/
theorem selected_conditional (h : PhaseInputs p) (tr : SharpTrace D.val (enlarged p D) γ)
    (enc : Encloses D.val s) (ref : Reference p s T) (estimate : OnReference p s T D γ)
    (et : Encloses D.val t) (lim : FixedSideLimit p t P) :
    conditionalLaw P D.val (periodicExterior t D.val) γ
      (TraceKernel.restrict D.val (TraceKernel.given T γ)) := by
  have ht : T ∈ enlarged p D := Or.inl (Or.inl (Or.inl ⟨s,Nat.zero_le _,enc,ref⟩))
  have hin : P ∈ enlarged p D := Or.inr ⟨t,et,lim⟩
  obtain ⟨a,ha,hl⟩ := lim
  have : IsMarkovKernel (TraceKernel.given T γ) := TraceKernel.given_markov T γ
  apply conditional hl.1 D.property.1.1 (periodic_open D t) tr.1 (read_periodic tr hin et)
  obtain ⟨W,ho,_,hs,hs',ht'⟩ := two_charts enc et
  obtain ⟨C,hcmp,hle⟩ := selected_comparison h hs' ht' ref ha hl
  intro d f b k hf H hh
  obtain ⟨v,hm,hv⟩ := estimate f b k hf
  exact transfer tr hin ht ref enc ho hs hle C.coe_nonneg hcmp ha hl
    (Ramp.admissible_cylinder (fun i => (hf i).2) b k).observable
    (Test01.ramp hf b k).basic hm (fun G hg => ha.eventually (hm.torus t et G hg)) hv hh

/-- At each domain, construct a trace and a conditional kernel simultaneously
for all fixed-side limits and for the original family of Theorem 1.1. -/
theorem selected_interior (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (est : SurfacePrediction p) (D : Domain) :
    ∃ (γ : TraceMap) (k : InteriorKernel D.val),
      SharpTrace D.val (enlarged p D) γ ∧ validFor p D 0 γ k ∧
      ∀ t, Encloses D.val t → ∀ P, FixedSideLimit p t P →
        conditionalLaw P D.val (periodicExterior t D.val) γ k := by
  obtain ⟨s,K,Q,T,f,hk,hc,hw,small,enc,hq,ht,hac,hf,hest⟩ := reference_data h est D
  have hx := ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison
  have hen := Infrared.smooth_energy (Heat.sampling heat hk hc small) hk (h.gaussian p.mass)
    h.pair h.chart hq
  have near (P) (hp : P ∈ enlarged p D) :
      ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧ marginal P W ≪ marginal Q W := by
    obtain ⟨W,ho,hs,hle⟩ := enlarged_near h enc ht hp
    exact ⟨W,ho,hs,hle.trans (hac.map (measurable_observe W))⟩
  obtain ⟨γ,tr,carry⟩ := prescribed_for hq.2.1 hk hw hen hf near
  have hin : T ∈ enlarged p D := Or.inl (Or.inl (Or.inl ⟨s,Nat.zero_le _,enc,ht⟩))
  have estimate : OnReference p s T D γ := by
    intro d b a k hb
    exact ⟨_,layer_ramp p D hb a k,approx_of_finite hin tr.1 carry h heat hk hc hw small
      hq ht (Test01.ramp hb a k).basic (hest b a k hb)⟩
  exact ⟨γ,_,tr,valid h.spin h.comparison hx (sharpTrace_mono subset_union_left tr)
    (Nat.zero_le _) enc ht estimate,fun _ et _ lim => selected_conditional h tr enc ht estimate et lim⟩

end Prediction

/-- The same trace and interior law also work for any subsequential limit
on another fixed even side containing the buffered chart (Proposition 5.1). -/
def FixedSideLaws (p : Parameters) (K : Specification) : Prop :=
  ∀ D : Domain, SharpTrace D.val (Prediction.enlarged p D) (K.trace D) ∧
    ∀ t, Encloses D.val t → ∀ P, FixedSideLimit p t P →
      ReadFrom P (periodicExterior t D.val) (K.trace D) ∧
      conditionalLaw P D.val (periodicExterior t D.val) (K.trace D) (K.inside D)

/-- Choose one family of resampling kernels for a fixed limit law. Distinct
subsequential limits need not have the same exterior distribution. -/
theorem FixedSideLaws.resampling {p : Parameters} {K : Specification} {t : ℕ} {P : State}
    (fixed : FixedSideLaws p K) (common : CommonLaws p K) (lim : FixedSideLimit p t P) :
    ∃ R : Domain → Kernel Field Field, ∀ D : Domain, Encloses D.val t →
      resamplingLaw P D.val (periodicExterior t D.val) (K.trace D) (K.inside D) (R D) ∧
      ∀ E : Domain, D.val ⊆ E.val → Encloses E.val t → consistent P (R D) (R E) := by
  obtain ⟨_,_,hc⟩ := common
  have law (D : Domain) : ∃ R : Kernel Field Field, Encloses D.val t →
      resamplingLaw P D.val (periodicExterior t D.val) (K.trace D) (K.inside D) R := by
    by_cases hd : Encloses D.val t
    · have hv := (hc D).2.2.1
      have : IsMarkovKernel (K.inside D) := hv.1
      have hp : FieldLaw P := by obtain ⟨_,_,hl⟩ := lim; exact hl.1
      obtain ⟨R,hr⟩ := TorusResample.exists_kernel hp (fixed D).1.1 hv.2.1
        ((fixed D).2 t hd P lim).2
      exact ⟨R,fun _ => hr⟩
    · exact ⟨0,fun he => (hd he).elim⟩
  choose R hr using law
  exact ⟨R,fun D hd => ⟨hr D hd,fun E sub he =>
    Transition.nested_kernels (periodicExterior_antitone t sub) (hr D hd) (hr E he)⟩⟩

theorem NetRisk.fixed_sides {p : Parameters} (h : PhaseInputs p)
    (heat : Heat.LineEstimate) (src : NetRisk.Estimates) :
    ∃ K, CommonLaws p K ∧ FixedSideLaws p K := by
  have risk : Prediction.SurfaceRisk p := by
    intro D hne
    obtain ⟨R,hR⟩ := D.property.2.closure.subset_closedBall (0 : Space)
    filter_upwards [Threshold.ref_tendsto.eventually (eventually_gt_atTop (8*(R+1)))] with j hj
    exact NetRisk.risk_estimates h src D hne hR hj
  choose γ k tr val cond using Prediction.selected_interior h heat
    (Prediction.surface_prediction_of_risk h heat risk)
  obtain ⟨K,hK,hγ,hk⟩ := h.assemble γ k
    (fun D => CommonTrace.sharpTrace_mono subset_union_left (tr D)) val
  refine ⟨K,hK,?_⟩
  unfold FixedSideLaws
  rw [hγ,hk]
  exact fun D => ⟨tr D,fun t et P lim =>
    ⟨CommonTrace.read_periodic (tr D) (Or.inr ⟨t,et,lim⟩) et,cond D t et P lim⟩⟩

end QuarticField
end
