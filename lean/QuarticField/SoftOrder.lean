-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ExteriorTests
public import QuarticField.Extension

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace SoftOrder
open scoped MeasureTheory

variable {Ω : Type} {t e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {f g : Ω → ℝ}

omit [IsFiniteMeasure μ] in
theorem positive_event (hf : Integrable f μ) (hg : Integrable g μ)
    {A : Set Ω} (ha : MeasurableSet A) (he : MeasurableSet {x | f x < g x}) :
    (∫ x in A, g x ∂μ) - (∫ x in A, f x ∂μ) ≤
      (∫ x in {x | f x < g x}, g x ∂μ) - ∫ x in {x | f x < g x}, f x ∂μ := by
  have h : Integrable (fun x => g x - f x) μ := hg.sub hf
  rw [← integral_sub hg.integrableOn hf.integrableOn,
    ← integral_sub hg.integrableOn hf.integrableOn, ← integral_indicator ha, ← integral_indicator he]
  refine integral_mono (h.indicator ha) (h.indicator he) fun x => ?_
  by_cases hx : x ∈ A <;> by_cases hy : f x < g x <;>
    simp [Set.indicator, hx, hy] <;> linarith

/-- A trace predictor that dominates the tested expectations up to ε
and overshoots the mean by at most ε gives an error of at most 3ε on
every exterior event. The exceptional set where the predictor exceeds
the trace conditional mean is a trace event. -/
theorem comparison (ht : t ≤ m₀) (he : e ≤ m₀)
    (hle : t ≤ eventuallyMeasurableSpace e (ae μ))
    (hf : Integrable f μ) (hg : Integrable g μ) (hm : Measurable[t] g) {ε : ℝ}
    (hupper : ∀ A, MeasurableSet[e] A →
      (∫ x in A, f x ∂μ) ≤ (∫ x in A, g x ∂μ) + ε)
    (hmean : (∫ x, g x ∂μ) ≤ (∫ x, f x ∂μ) + ε)
    (A : Set Ω) (ha : MeasurableSet[e] A) :
    (∫ x in A, f x ∂μ) ≤ (∫ x in A, μ[f | t] x ∂μ) + 3*ε := by
  let B := {x | μ[f | t] x < g x}
  have hb : MeasurableSet[t] B := measurableSet_lt stronglyMeasurable_condExp.measurable hm
  obtain ⟨C,hc,hbc⟩ := hle _ hb.compl
  have hcomp := hupper C hc
  rw [← Measure.restrict_congr_set hbc] at hcomp
  have h := positive_event (f := μ[f | t]) integrable_condExp hg (he A ha) (ht _ hb)
  rw [setIntegral_condExp ht hf hb] at h
  linarith only [h, hupper A ha, hcomp, hmean,
    integral_add_compl (ht _ hb) hg, integral_add_compl (ht _ hb) hf]

theorem identify (ht : t ≤ m₀) (he : e ≤ m₀)
    (hle : t ≤ eventuallyMeasurableSpace e (ae μ)) (hf : Integrable f μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : Ω → ℝ, Integrable g μ ∧ Measurable[t] g ∧
      (∀ A, MeasurableSet[e] A → (∫ x in A, f x ∂μ) ≤ (∫ x in A, g x ∂μ) + ε) ∧
      (∫ x, g x ∂μ) ≤ (∫ x, f x ∂μ) + ε) :
    μ[f | e] =ᵐ[μ] μ[f | t] := by
  have bound (A : Set Ω) (ha : MeasurableSet[e] A) :
      (∫ x in A, f x ∂μ) ≤ ∫ x in A, μ[f | t] x ∂μ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g,hg,hm,hu,hv⟩ := h (ε/3) (by positivity)
    exact (comparison ht he hle hf hg hm hu hv A ha).trans_eq (by ring)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' he
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
    (Squeeze.aestronglyMeasurable_of_le_eventuallyMeasurableSpace hle
      stronglyMeasurable_condExp.aestronglyMeasurable)
  intro A ha _
  rw [setIntegral_condExp he hf ha]
  have heq := integral_add_compl (he _ ha)
    (show Integrable μ[f | t] μ from integrable_condExp)
  rw [integral_condExp ht] at heq
  linarith only [bound A ha, bound _ ha.compl, heq, integral_add_compl (he _ ha) hf]

open ExteriorTests
variable {P : State} {D : Set Space} {γ : TraceMap} {F : Field → ℝ}

def Approximated (P : State) (D : Set Space) (γ : TraceMap) (F : Field → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Field → ℝ, Integrable g P.toMeasure ∧ Measurable[traceSigma γ] g ∧
    (∀ H, Test01 (exterior D) H →
      (∫ X, F X*H X ∂P.toMeasure) ≤ (∫ X, g X*H X ∂P.toMeasure) + ε) ∧
    expectation P g ≤ expectation P F + ε

theorem agreement (hp : FieldLaw P) (hm : Measurable γ) (hr : ReadFrom P (exterior D) γ)
    (hf : Integrable F P.toMeasure) (h : Approximated P D γ F) :
    Tests.Agrees (regionSigma (exterior D)) (traceSigma γ) P.toMeasure F := by
  refine identify hm.comap_le (regionSigma_le _) hr.inclusion hf ?_
  intro ε hε
  obtain ⟨g,hg,hgm,ht,he⟩ := h ε hε
  exact ⟨g,hg,hgm,events hp isClosed_closure.isOpen_compl hf hg ht,he⟩

theorem lower (hp : FieldLaw P) (hm : Measurable γ) (hr : ReadFrom P (exterior D) γ)
    (hf : Integrable F P.toMeasure) (h : Approximated P D γ (-F)) :
    Tests.Agrees (regionSigma (exterior D)) (traceSigma γ) P.toMeasure F := by
  have ht := (condExp_neg F (regionSigma (exterior D)) (μ := P.toMeasure)).symm.trans
    ((agreement hp hm hr hf.neg h).trans (condExp_neg F _))
  filter_upwards [ht] with X hx
  exact neg_injective hx

end SoftOrder

end QuarticField
end
