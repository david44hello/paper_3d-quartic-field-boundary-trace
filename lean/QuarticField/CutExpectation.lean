-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderTests
public import QuarticField.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace PinOrder
open scoped ENNReal

/-- Error on a bounded signed observable when conditioning on E. -/
theorem condition_error {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : Set Ω}
    (he : MeasurableSet E) (hp : 0 < μ E) (hv : ν = (μ E)⁻¹ • μ.restrict E)
    (f : Ω → ℝ) (hf : Measurable f) {M : ℝ} (hm : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2*M * μ.real Eᶜ := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hm x)
  have ha (τ : Measure Ω) [IsFiniteMeasure τ] :
      |∫ x, f x ∂τ| ≤ M * τ.real Set.univ := by
    have h := norm_integral_le_of_norm_le (μ := τ) (integrable_const M)
      (f := f) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hm x)
    simpa only [Real.norm_eq_abs, integral_const, smul_eq_mul, mul_comm] using h
  have hs : (∫ x in E, f x ∂μ) = μ.real E * ∫ x, f x ∂ν := by
    rw [hv, integral_smul_measure, measureReal_def, ENNReal.toReal_inv, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne', one_mul]
  have hc := ha (μ.restrict Eᶜ)
  rw [measureReal_def, Measure.restrict_apply_univ] at hc
  have hn := ha ν
  rw [probReal_univ, mul_one] at hn
  have hd : μ.real E + μ.real Eᶜ = 1 := probReal_add_probReal_compl he
  rw [← integral_add_compl he hi, hs]
  have eq : (μ.real E * ∫ x, f x ∂ν) + (∫ x in Eᶜ, f x ∂μ) - (∫ x, f x ∂ν) =
      (∫ x in Eᶜ, f x ∂μ) - μ.real Eᶜ * ∫ x, f x ∂ν := by
    linarith only [congrArg (fun t => t * ∫ x, f x ∂ν) hd]
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  change |∫ x in Eᶜ, f x ∂μ| ≤ M * μ.real Eᶜ at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hn (measureReal_nonneg (μ := μ) (s := Eᶜ))]

def cost (p : Parameters) (n R : ℕ) (b : Bool) : ℝ :=
  (pinned p n (cube n R) (fixedPins n R b)).toMeasure.real (cutEvent n (cube n R))ᶜ

theorem cost_nn (p : Parameters) (n R : ℕ) (b : Bool) : 0 ≤ cost p n R b := measureReal_nonneg

theorem cost_small (p : Parameters) (spin : Inputs.SpinInequalities) (R : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b : Bool, cost p n R b < ε := by
  obtain ⟨c,hc,he⟩ := Cut.pinned_cost p Free.green_bounds spin.finite
  intro ε hε
  filter_upwards [he, (cut_error_vanishes R hc).eventually (gt_mem_nhds hε)] with n hn ht
  intro b
  have h := ((hn _ _ (fixed_admissible n R b)).2 Finset.univ).2.1
  rw [admitted_eq, Finset.card_univ, Fintype.card_coe] at h
  exact h.trans_lt ht

def boxes (p : Parameters) (n R : ℕ) (b : Bool) : State :=
  cutField p n (cube n R) (fixedPins n R b)

theorem is_box (p : Parameters) (n R : ℕ) (b : Bool) : CutBox p n R b (boxes p n R b) := by
  obtain ⟨P,hP,_⟩ := cutBox_exists p n R b
  rw [hP.eq_cutField] at hP
  exact hP

theorem bound (p : Parameters) (n R : ℕ) (b : Bool)
    (F : Field → ℝ) (hf : Measurable F) {M : ℝ} (hm : ∀ X, |F X| ≤ M) :
    |expectation (fixedBox p n R b) F - expectation (boxes p n R b) F| ≤
      2*M * cost p n R b := by
  unfold expectation boxes fixedBox pinnedField cutField
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_boxField _ _).aemeasurable hf.aestronglyMeasurable]
  exact condition_error (pinned p n (cube n R) (fixedPins n R b)).toMeasure
    (cutPinned p n (cube n R) (fixedPins n R b)).toMeasure (cut_measurable _ _)
    (cutEvent_pos _ _ _ _) rfl
    (F ∘ boxField n (cube n R)) (hf.comp (measurable_boxField _ _)) (fun _ => hm _)

theorem cut_limit {p : Parameters} {n r : ℕ → ℕ} {b : Bool} {P : State}
    (h : LocalWeak (fun j => fixedBox p (n j) (r j) b) P)
    (hc : Tendsto (fun j => cost p (n j) (r j) b) atTop (𝓝 0)) :
    LocalWeak (fun j => boxes p (n j) (r j) b) P := by
  refine ⟨h.1, fun _ => cutField_law _ _ _ _, ?_⟩
  intro F hf
  obtain ⟨M,hm⟩ := hf.2.1
  have he : Tendsto (fun j => 2*M * cost p (n j) (r j) b) atTop (𝓝 0) := by
    simpa using hc.const_mul (2*M)
  have h0 : Tendsto (fun j => expectation (fixedBox p (n j) (r j) b) F -
      expectation (boxes p (n j) (r j) b) F) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using he.neg) he
      (fun j => (abs_le.mp (bound p _ _ b F hf.1 hm)).1)
      (fun j => (abs_le.mp (bound p _ _ b F hf.1 hm)).2)
  have hi : Tendsto (fun j => expectation (fixedBox p (n j) (r j) b) F)
      atTop (𝓝 (expectation P F)) := h.2.2 _ hf
  simpa only [sub_sub_cancel, sub_zero, expectation] using hi.sub h0

end PinOrder

end QuarticField
end
