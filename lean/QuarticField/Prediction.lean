-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bound on the tested error using a real tuning parameter. No
integrability of the product needs to be assumed. -/
theorem error {μ : Measure Ω} [IsProbabilityMeasure μ] {w H : Ω → ℝ}
    {B : ℝ} (hH : ∀ᵐ x ∂μ, |H x| ≤ B) (hw : Integrable (fun x => w x ^ 2) μ)
    (r : ℝ) (hr : 0 < r) :
    2*r * |∫ x, w x * H x ∂μ| ≤ r^2 * (∫ x, w x ^ 2 ∂μ) + B^2 := by
  have h := norm_integral_le_of_norm_le
    ((hw.const_mul (r^2)).add (integrable_const (μ := μ) (B^2)))
    (f := fun x => 2*r * (w x * H x)) (by
      filter_upwards [hH] with x hx
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,
        abs_of_pos hr, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h₂ := sq_nonneg (r * |w x| - |H x|)
      rw [sub_sq, mul_pow, sq_abs] at h₂
      linarith only [h₁, h₂])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*r),
    integral_add (hw.const_mul _) (integrable_const _), integral_const_mul, integral_const] at h
  simpa using h

/-- Limit argument used in Proposition 5.1. The two tested errors
involve the same scalar A k for all sufficiently large k.
The first probability space may vary with n. -/
theorem test_limit {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μ : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (w : ∀ n, ℕ → Ωn n → ℝ) (W : ℕ → Ω → ℝ)
    (h : ∀ n, Ωn n → ℝ) (H : Ω → ℝ) (B C J K : ℝ) (A : ℕ → ℝ)
    (bh : ∀ n, ∀ᵐ x ∂μ n, |h n x| ≤ B)
    (bH : ∀ᵐ x ∂ν, |H x| ≤ B)
    (lim : ∀ᶠ k in atTop, Tendsto (fun n => ∫ x, w n k x * h n x ∂μ n)
      atTop (𝓝 (J - A k)))
    (val : ∀ᶠ k in atTop, (∫ x, W k x * H x ∂ν) = K - A k)
    (first : ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      Integrable (fun x => w n k x ^ 2) (μ n) ∧ (∫ x, w n k x ^ 2 ∂μ n) ≤ C / k)
    (second : ∀ᶠ k in atTop,
      Integrable (fun x => W k x ^ 2) ν ∧ (∫ x, W k x ^ 2 ∂ν) ≤ C / k) :
    J = K := by
  have hb (r : ℝ) (hr : 0 < r) : 2*r * |J - K| ≤ 2*B^2 := by
    have ht : Tendsto (fun k : ℕ => 2 * (r^2 * (C / (k:ℝ)) + B^2))
        atTop (𝓝 (2*B^2)) := by
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat C).const_mul (r^2)).add_const
        (B^2)).const_mul 2
    refine ge_of_tendsto ht ?_
    filter_upwards [lim, val, first, second] with k limk valk firstk secondk
    have hl : 2*r * |J - A k| ≤ r^2 * (C / k) + B^2 := by
      refine le_of_tendsto (limk.abs.const_mul (2*r)) ?_
      filter_upwards [firstk] with n hn
      exact (error (bh n) hn.1 r hr).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hn.2 (sq_nonneg r)) _)
    have hc := error bH secondk.1 r hr
    rw [valk] at hc
    have hd := mul_le_mul_of_nonneg_left secondk.2 (sq_nonneg r)
    have he := mul_le_mul_of_nonneg_left (abs_sub_le (J - A k) 0 (K - A k)) (by positivity : 0 ≤ 2*r)
    rw [sub_zero, zero_sub, abs_neg, sub_sub_sub_cancel_right] at he
    linarith only [hl, hc, hd, he]
  by_contra hne
  have pos := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := hb ((B^2+1)/|J-K|) (by positivity)
  rw [mul_assoc, div_mul_cancel₀ _ pos.ne'] at h
  linarith

end Prediction

end QuarticField
end
