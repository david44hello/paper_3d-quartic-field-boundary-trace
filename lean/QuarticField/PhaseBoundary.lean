-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PhaseLimits
public import QuarticField.HighMass
public import QuarticField.ReferenceCompare
public import QuarticField.ReferenceSymmetry
public import QuarticField.TranslateTest
public import QuarticField.PinConverse
public import QuarticField.DensityMixture

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Inputs Threshold

/-- One local subsequential limit of increasing reference tori. The
reference states at the finitely many initial indices can be arbitrary
field laws. -/
def ReferenceCluster (p : Parameters) : Prop :=
  ∃ (σ : ℕ → ℕ) (T : ℕ → State) (Q : State), Tendsto σ atTop atTop ∧
    (∀ᶠ j in atTop, Reference p (refIndex (σ j)) (T j)) ∧ LocalWeak T Q

namespace PhaseInputs
variable {p : Parameters} {K : Specification} (h : PhaseInputs p)

include h

theorem comparison : Comparison.FixedDistance p :=
  (Comparison.fixed_distance_bounds h.spin h.corners h.thin h.insertion).1

theorem bound : ReferencePair.Bound p :=
  Infrared.all_masses h.pair h.add h.gaussian h.small h.dir h.chart

theorem ray :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
      hotMasses p = Ioi (criticalMass p) ∧ Tendsto (adjusted p) atTop (𝓝 (criticalMass p)) :=
  ReferencePair.susceptibility_ray h.zhao h.scales h.spin h.pair h.four h.add h.mean
    h.gaussian h.small h.dir h.chart h.modes.constant_modes

/-- The three regimes in Theorem 7.1, using the common bounded-domain
laws and the two indicated compactness assertions. -/
theorem phase (common : CommonLaws p K) (tight : Mesh.MixtureCompact p)
    (cluster : ReferenceCluster p) : PhaseBoundary p K := by
  obtain ⟨nonempty,lower,ray,hm⟩ := h.ray
  refine ⟨nonempty,lower,ray,fun h0 => ?_⟩
  obtain ⟨σ,T,Q,hσ,href,ht⟩ := cluster
  have side_limit : Tendsto (fun j => (side (refIndex (σ j)) : ℝ)) atTop atTop :=
    ref_tendsto.comp hσ
  have fixed := h.comparison
  have hd := Mesh.reference_dlr h.spin fixed common tight side_limit href ht
  have fourth := SmearLimit.uniform_reference_fourth h.spin fixed h0 h.chart side_limit href
  have cold (hc : p.mass < criticalMass p) :
      ∃ P P', DLR p K P ∧ DLR p K P' ∧ P ≠ P' ∧ Invariant P ∧ Invariant P' ∧ Opposite P P' := by
    have sym := ReferenceSymmetry.reference_limit continuous_smear_translation href ht
    exact PhaseLimits.coexist h0 hc hm h.zhao hσ href ht h.chart fourth hd sym.1 (sym.2 h0)
  have endpoint (hc : p.mass = criticalMass p) : ∃! P, DLR p K P :=
    Critical.uniqueness h.spin h.pair h.mean h.scales h.bound h0 hc hm common
      (uniform_densities h.spin fixed) tight.box.exists_limit
  refine ⟨⟨?_,?_⟩,cold,?_⟩
  · intro hu
    by_contra! hc
    obtain ⟨P,P',hP,hP',hne,_⟩ := cold hc
    exact hne (hu.unique hP hP')
  · intro hc
    rcases hc.eq_or_lt with he|hh
    · exact endpoint he.symm
    exact Mesh.above h.spin fixed common tight.box
      (Mesh.interior_approx h.spin fixed common tight.box) ray hh
  · intro hc P hp
    rw [(endpoint hc).unique hp hd]
    exact PhaseLimits.decay h0 hc hm h.pair h.bound h.pairs hσ href ht h.chart fourth

theorem bounded (ghs : GHS p) (hm : InteriorMean p)
    (common : CommonLaws p K) (tight : Mesh.MixtureCompact p) : BoundedMarkov p K :=
  Mesh.bounded_markov h.spin h.pair h.add ghs hm h.gaussian h.small h.dir h.chart h.comparison
    common tight.box (fun _ => Mesh.converse h.spin h.comparison common tight)
    (Mesh.interior_approx h.spin h.comparison common tight.box)

theorem unbounded (common : CommonLaws p K) (tight : Mesh.MixtureCompact p)
    (pred : SoftOrder.LocalizedTests p K) : UnboundedMarkov p K :=
  Mesh.unbounded_markov h.spin h.comparison common tight.box
    (Mesh.interior_approx h.spin h.comparison common tight.box) pred

end PhaseInputs

end QuarticField
end
