-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Tail
open scoped ENNReal

/-- On the translated cube [r,2r]³, the inverse three-halves power
is at least 1/(4 r²) for r ≥ 1. Its volume is r³. -/
theorem cube (f : Space → ℝ) (c R : ℝ) (hc : 0 < c)
    (hf : ∀ x, R ≤ ‖x‖ → c / (‖x‖ * Real.sqrt ‖x‖) ≤ f x)
    (r : ℝ) (h1 : 1 ≤ r) (hR : R ≤ r) :
    ENNReal.ofReal (c * r / 4) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  let S := Icc (fun _ : Fin 3 => r) (fun _ => 2*r)
  have hr : 0 < r := by linarith
  have hv : volume S = ENNReal.ofReal (r^3) := by
    simp [S, Real.volume_Icc_pi, show 2*r-r = r by ring, ENNReal.ofReal_pow hr.le]
  have hl (x : Space) (hx : x ∈ S) : c / (4*r^2) ≤ f x := by
    have hlo : r ≤ ‖x‖ := (hx.1 0).trans
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0))
    have hhi : ‖x‖ ≤ 2*r := by
      refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr ?_
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (hr.trans_le (hx.1 i))]
      exact hx.2 i
    have hn := hr.trans_le hlo
    refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_) (hf x (hR.trans hlo))
    have hq : Real.sqrt ‖x‖ ≤ ‖x‖ :=
      (Real.sqrt_le_iff).mpr ⟨hn.le, by nlinarith [h1.trans hlo]⟩
    nlinarith [mul_le_mul_of_nonneg_left hq hn.le, pow_le_pow_left₀ hn.le hhi 2]
  have eq : c*r/4 = c/(4*r^2) * r^3 := by field_simp
  rw [eq, ENNReal.ofReal_mul (by positivity), ← hv, ← lintegral_indicator_const measurableSet_Icc]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (hl x hx)
  rw [indicator_of_notMem hx]
  exact bot_le

theorem infinite (f : Space → ℝ) (c R : ℝ) (hc : 0 < c)
    (hf : ∀ x, R ≤ ‖x‖ → c / (‖x‖ * Real.sqrt ‖x‖) ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ⊤ := by
  by_contra hn
  let d := ∫⁻ x, ENNReal.ofReal (f x)
  let r := max (max R 1) ((4 * d.toReal + 1) / c)
  have h := cube f c R hc hf r (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_left (le_max_left _ _))
  have haux : (4 * d.toReal + 1) / c ≤ r := le_max_right _ _
  have hpos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_of_le_left (le_max_right _ _))
  have hbound : (ENNReal.ofReal (c*r/4)).toReal ≤ d.toReal := ENNReal.toReal_mono hn h
  rw [ENNReal.toReal_ofReal (by positivity)] at hbound
  linarith [(div_le_iff₀ hc).mp haux]

theorem divergence (f : Space → ℝ) (c R : ℝ) (hc : 0 < c)
    (hf : ∀ x, R ≤ ‖x‖ → c / (‖x‖ * Real.sqrt ‖x‖) ≤ f x) :
    ¬ Integrable f volume := by
  intro hint
  have h := hint.hasFiniteIntegral
  have le : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ∫⁻ x, ‖f x‖ₑ := by
    apply lintegral_mono
    intro x
    simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [infinite f c R hc hf] at le
  exact h.not_ge le

end Tail

theorem PowerBounds.divergent {f : Space → ℝ} (h : PowerBounds f) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ⊤ := by
  obtain ⟨c, _, R, hc, _, _, hf⟩ := h
  exact Tail.infinite f c R hc fun z hz => (hf z hz).1

end QuarticField
end
