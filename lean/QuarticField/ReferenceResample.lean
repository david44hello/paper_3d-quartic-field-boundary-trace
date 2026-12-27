-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusResample
public import QuarticField.CollarRecover
public import QuarticField.GlueRead
public import QuarticField.ReferenceTheorem

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
variable {p : Parameters} {D : Domain} {γ : TraceMap} {k : InteriorKernel D.val}
  {s₀ : ℕ}

/-- A single transition per side and domain suffices because the
reference law at a fixed side is unique. -/
theorem reference_resample (hγ : Measurable γ) (hk : validFor p D s₀ γ k) (s : ℕ) :
    ∃ R : Kernel Field Field, s₀ ≤ s → Encloses D.val s → ∀ P, Reference p s P →
      resamplingLaw P D.val (periodicExterior s D.val) γ k R := by
  by_cases he : s₀ ≤ s ∧ Encloses D.val s ∧ ∃ P, Reference p s P
  · obtain ⟨hs,hd,P,hp⟩ := he
    have : IsMarkovKernel k := hk.1
    obtain ⟨R,hR⟩ := TorusResample.exists_kernel hp.2.1 hγ hk.2.1 (hk.2.2.1 s hs hd P hp)
    exact ⟨R,fun _ _ _ hq => hp.unique hq ▸ hR⟩
  · exact ⟨0,fun hs hd P hp => (he ⟨hs,hd,P,hp⟩).elim⟩

/-- A common measurable reader of every test gives a single transition
for all the box limits. -/
theorem box_resample (hγ : Measurable γ) (hk : validFor p D s₀ γ k)
    (hr : ∀ P, BoxLimit p P → ReadFrom P (exterior D.val) γ)
    (recov : ∀ f, Collar.Recover D p f) :
    ∃ R : Kernel Field Field, ∀ P, BoxLimit p P → resamplingLaw P D.val (exterior D.val) γ k R := by
  have : IsMarkovKernel k := hk.1
  obtain ⟨G,hG,ht⟩ := glue_read (D := D.val) (U := exterior D.val)
    (family := {P | BoxLimit p P}) recov
  refine ⟨GlueKernel.transition G γ k,fun P hp => ?_⟩
  obtain ⟨ν,hν⟩ := hp.fieldLaw
  exact GlueKernel.law hG hγ (hr P hp) hk.2.1 (hk.2.2.2 P hp) hν (ht P hp ν hν)

end QuarticField
end
