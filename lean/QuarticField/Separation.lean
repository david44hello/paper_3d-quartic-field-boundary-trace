-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements
public import QuarticField.Squeeze

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
open scoped MeasureTheory

variable {P : State} {D U : Set Space} {γ : TraceMap}

theorem ReadFrom.inclusion (h : ReadFrom P U γ) :
    traceSigma γ ≤ eventuallyMeasurableSpace (regionSigma U) (ae P.toMeasure) := by
  obtain ⟨v, hv, eq⟩ := h
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨v ⁻¹' A, hv hA, ?_⟩
  filter_upwards [eq] with X hX
  simp only [mem_preimage, hX]

theorem separated_of_indicators (hm : Measurable γ) (he : ReadFrom P (exterior D) γ)
    (hi : ∀ A : Set Field, MeasurableSet[regionSigma D] A →
      P.toMeasure⟦A | regionSigma (exterior D)⟧ =ᵐ[P.toMeasure] P.toMeasure⟦A | traceSigma γ⟧) :
    Separated P D γ := by
  intro A B hA hB
  exact Squeeze.condProb_inter_ae_eq_mul_of_interior_indicators' hm.comap_le
    (regionSigma_le _) he.inclusion ((regionSigma_le D).trans le_eventuallyMeasurableSpace)
    le_eventuallyMeasurableSpace hi hA hB

theorem conditionalLaw.separated {k : InteriorKernel D}
    (hk : conditionalLaw P D (exterior D) γ k) (hm : Measurable γ)
    (he : ReadFrom P (exterior D) γ) : Separated P D γ := by
  apply separated_of_indicators hm he
  rintro _ ⟨A, hA, rfl⟩
  have hf : Measurable[traceSigma γ] (fun X => (k (γ X)).real A) :=
    (k.measurable_coe hA).ennreal_toReal.comp (Measurable.of_comap_le le_rfl)
  have ha := (hf.stronglyMeasurable.aestronglyMeasurable (μ := P.toMeasure)).congr (hk A hA)
  exact (condExp_of_aestronglyMeasurable' hm.comap_le ha integrable_condExp).symm.trans
    (Squeeze.condExp_condExp_of_le_eventuallyMeasurableSpace hm.comap_le
      (regionSigma_le _) he.inclusion _)

/-- The bounded-domain spatial Markov conclusion for each locally normal
solution, with the same trace as the common specification. -/
theorem DLR.separated {p : Parameters} {K : Specification} (hc : CommonLaws p K)
    (hp : DLR p K P) (d : Domain) : Separated P d.val (K.trace d) := by
  obtain ⟨_, _, h⟩ := hc
  have ht := (h d).1
  exact (hp.2 d).separated ht.1
    (ht.2.1 P (Or.inr hp.1)).2

/-- Upper and lower comparisons are used separately in the two ordered states. -/
def OneSided (P : State) (D : Set Space) (γ : TraceMap) (f : Field → ℝ) : Prop :=
  ∃ g : ℕ → Field → ℝ,
    (∀ᶠ n in atTop, AEStronglyMeasurable[traceSigma γ] (g n) P.toMeasure) ∧
    (∀ᶠ n in atTop, Integrable (g n) P.toMeasure) ∧
    ((∀ᶠ n in atTop, P.toMeasure[f | regionSigma (exterior D)] ≤ᵐ[P.toMeasure] g n) ∨
     (∀ᶠ n in atTop, g n ≤ᵐ[P.toMeasure] P.toMeasure[f | regionSigma (exterior D)])) ∧
    Tendsto (fun n => ∫ X, g n X ∂P.toMeasure) atTop (𝓝 (∫ X, f X ∂P.toMeasure))

theorem OneSided.identify {f : Field → ℝ} (h : OneSided P D γ f)
    (hf : Integrable f P.toMeasure) (hm : Measurable γ) (he : ReadFrom P (exterior D) γ) :
    P.toMeasure[f | regionSigma (exterior D)] =ᵐ[P.toMeasure] P.toMeasure[f | traceSigma γ] := by
  obtain ⟨g, hg, hi, horder, hlim⟩ := h
  rcases horder with hmaj | hmin
  · exact Squeeze.condExp_ae_eq_of_majorants_filter' hm.comap_le (regionSigma_le _)
      he.inclusion le_eventuallyMeasurableSpace hf hg hi hmaj hlim
  · exact Squeeze.condExp_ae_eq_of_minorants_filter' hm.comap_le (regionSigma_le _)
      he.inclusion le_eventuallyMeasurableSpace hf hg hi hmin hlim

end QuarticField
end
