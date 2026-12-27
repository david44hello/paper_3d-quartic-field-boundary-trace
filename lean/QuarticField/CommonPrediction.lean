-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PredictionTransfer
public import QuarticField.FreePeriodic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
namespace Prediction
open ExteriorTests CommonTrace

variable {P T : State} {γ : TraceMap} {U W : Set Space} {D : Domain}
  {p : Parameters} {s t N : ℕ}

/-- A sequence with the screening properties of LayerMean and approximation
on one reference side. The construction uses finite-volume predictions. -/
def OnReference (p : Parameters) (s : ℕ) (T : State) (D : Domain) (γ : TraceMap) : Prop :=
  ∀ {d : ℕ} (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ),
    (∀ i, Orthants.Positive D.val (f i)) →
    ∃ v : ℕ → Field → ℝ, LayerMean p D (Ramp.cylinder f a k) v ∧ Approx p s T D γ v

theorem two_charts (hs : Encloses D.val s) (ht : Encloses D.val t) :
    ∃ W : Set Space, IsOpen W ∧ Bornology.IsBounded W ∧ frontier D.val ⊆ W ∧
      Encloses W s ∧ Encloses W t := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨W,ho,hw,hW,hcomp⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure (Metric.isOpen_ball.inter Metric.isOpen_ball)
    (subset_inter hz hy)
  exact ⟨W,ho,hcomp.isBounded.subset subset_closure,frontier_subset_closure.trans hw,
    ⟨z,hW.trans inter_subset_left⟩,⟨y,hW.trans inter_subset_right⟩⟩

theorem valid (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hex : ∃ Q, BoxLimit p Q) (hγ : SharpTrace D.val (family p D N) γ)
    (hN : N ≤ s) (enc : Encloses D.val s) (ref : Reference p s T)
    (estimate : OnReference p s T D γ) :
    validFor p D N γ (TraceKernel.restrict D.val (TraceKernel.given T γ)) := by
  have : IsMarkovKernel (TraceKernel.given T γ) := TraceKernel.given_markov T γ
  have ht : T ∈ family p D N := Or.inl (Or.inl ⟨s,hN,enc,ref⟩)
  have hd := uniform_densities spin fixed
  refine ⟨TraceKernel.restrict_markov _ _,TraceKernel.restrict_supported _ _,?_,?_⟩
  · intro t hnt et P hp
    have hin : P ∈ family p D N := Or.inl (Or.inl ⟨t,hnt,et,hp⟩)
    apply conditional hp.2.1 D.property.1.1 (periodic_open D t) hγ.1 (read_periodic hγ hin et)
    obtain ⟨W,ho,hb,hs,hs',ht'⟩ := two_charts enc et
    obtain ⟨c,_,hle,_⟩ := hd.compare hex ho hb ht' hs' hp ref
    obtain ⟨C,hC,hcmp⟩ := compare_tori spin fixed hs' ht'
    intro d f a k hf H hh
    obtain ⟨v,hm,ha⟩ := estimate f a k hf
    exact transfer hγ hin ht ref enc ho hs hle hC hcmp tendsto_id hp.2
      (Ramp.admissible_cylinder (fun i => (hf i).2) a k).observable
      (Test01.ramp hf a k).basic hm (hm.torus t et) ha hh
  · intro P hp
    have hin : P ∈ family p D N := Or.inl (Or.inr hp)
    apply conditional hp.fieldLaw D.property.1.1 isClosed_closure.isOpen_compl hγ.1
      (hγ.2.1 P hin).2
    obtain ⟨W,ho,hb,hs,hs',_⟩ := two_charts enc enc
    obtain ⟨c,_,hle⟩ := hd W ho hb s T hs' ref
    have hle' := (hle P hp).1
    obtain ⟨b,B,L,hb,hL,hl⟩ := hp
    obtain ⟨C,hC,hcmp⟩ := compare_boxes spin fixed hs' hb hL
    intro d f a k hf H hh
    obtain ⟨v,hm,ha⟩ := estimate f a k hf
    exact transfer hγ hin ht ref enc ho hs hle' hC hcmp hb.1 hl
      (Ramp.admissible_cylinder (fun i => (hf i).2) a k).observable
      (Test01.ramp hf a k).basic hm (hm.boxes b B L hb hL) ha hh

def Estimates (p : Parameters) : Prop :=
  ∃ N : ℕ, ∀ D : Domain, ∀ γ : TraceMap, SharpTrace D.val (family p D N) γ →
    ∃ s ≥ N, Encloses D.val s ∧ ∃ T, Reference p s T ∧ OnReference p s T D γ

theorem identify (h : PhaseInputs p) (est : Estimates p) :
    PhaseInputs.Identification p := by
  obtain ⟨M,hM⟩ := est
  refine ⟨M,fun D γ hγ => ?_⟩
  obtain ⟨s,hs,he,T,ht,estimate⟩ := hM D γ hγ
  exact ⟨_,valid h.spin h.comparison
    (ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison) hγ hs he ht estimate⟩

end Prediction

open Inputs

theorem from_predictions
    (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p) (hm : ∀ p, InteriorMean p)
    (heat : Heat.LineEstimate) (estimate : ∀ p, Prediction.Estimates p)
    (localize : ∀ p K, CommonLaws p K → SoftOrder.LocalizedTests p K) : MainResults :=
  from_identification inputs ghs hm heat (fun p => Prediction.identify (inputs p) (estimate p))
    localize

end QuarticField
end
