-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Affine

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Laplace
open QuarticField.Affine LatticeGibbs.Quartic MvPolynomial Real
variable {I : Type} [Fintype I]

theorem increment {f : ℝ → ℝ} {t C : ℝ}
    (h : ∀ u, |u| ≤ |t| → ∃ d, HasDerivAt f d u ∧ |d| ≤ C) :
    |f t - f 0| ≤ C * |t| := by
  have hd (u : ℝ) (hu : u ∈ Icc (-|t|) |t|) : HasDerivAt f (deriv f u) u ∧
      ‖deriv f u‖ ≤ C := by
    obtain ⟨d,he,hb⟩ := h u (abs_le.mpr hu)
    rw [he.deriv,Real.norm_eq_abs]
    exact ⟨he,hb⟩
  have he := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deriv f) (fun u hu => (hd u hu).1.hasDerivWithinAt)
    (fun u hu => (hd u hu).2) (abs_le.mp (by simp : |(0:ℝ)| ≤ |t|))
    (abs_le.mp (le_refl |t|))
  simpa only [Real.norm_eq_abs, sub_zero] using he

theorem taylor {f g : ℝ → ℝ} {t C : ℝ}
    (h : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u, |u| ≤ |t| → ∃ d, HasDerivAt g d u ∧ |d| ≤ C) (hc : 0 ≤ C) :
    f t - f 0 - t*g 0 ≤ C*t^2 := by
  let F (u : ℝ) := f u - u*g 0
  have hd (u) (hu : |u| ≤ |t|) : ∃ d, HasDerivAt F d u ∧ |d| ≤ C*|t| :=
    ⟨g u - g 0, (h u).sub (hasDerivAt_mul_const (g 0)),
      (increment (t := u) (fun v hv => hg v (hv.trans hu))).trans
        (mul_le_mul_of_nonneg_left hu hc)⟩
  have ht := (le_abs_self _).trans (increment hd)
  rw [mul_assoc, ← sq, sq_abs] at ht
  unfold F at ht
  linarith only [ht]

variable (J : I → I → ℝ) (h r l g : I → ℝ)

def Z (t : ℝ) := partitionFn J (move h g t) r l

def M (φ : I → ℝ) := ∑ i, g i * φ i

def shifted (t : ℝ) := gibbsMeasure J (move h g t) r l

def average (t : ℝ) := ∫ φ, M g φ ∂shifted J h r l g t

omit [Fintype I] in
theorem stationary (t : ℝ) : move r 0 t = r := by ext; simp [move]

theorem slope_eq (φ : I → ℝ) : eval φ (Affine.slope g 0) = M g φ := by
  simp [Affine.slope,M]

theorem log_deriv (hl : ∀ i, 0 < l i) (t : ℝ) :
    HasDerivAt (fun u => log (Z J h r l g u)) (average J h r l g t) t := by
  have hd := moment_deriv J h r l g 0 hl 1 t
  simp only [map_one,mul_one,slope_eq,W,stationary] at hd
  have hp := partitionFn_pos J (move h g t) r l hl
  unfold average shifted
  rw [integral_gibbsMeasure _ _ _ _ hl]
  exact hd.log hp.ne'

theorem tilted_moment (hl : ∀ i, 0 < l i) (t m : ℝ) :
    let μ := gibbsMeasure J h r l
    let F := fun φ => exp (t * (M g φ - m))
    Integrable F μ ∧ (∫ φ, F φ ∂μ) =
      exp (log (Z J h r l g t) - log (Z J h r l g 0) - t*m) := by
  have he (φ) : weight J h r l φ * exp (t * (M g φ - m)) =
      weight J (move h g t) r l φ * exp (-(t*m)) := by
    have eq := Affine.shift J h r l g 0 t φ
    rw [W,stationary,slope_eq] at eq
    rw [mul_sub,sub_eq_add_neg,exp_add,← mul_assoc,← eq]
  have h0 : move h g 0 = h := by ext; simp [move]
  dsimp only
  constructor
  · refine integrable_gibbsMeasure _ _ _ _ hl ?_
    simp_rw [he]
    exact (integrable_weight J _ r l hl).mul_const _
  · rw [integral_gibbsMeasure _ _ _ _ hl, gibbsMean]
    simp_rw [he]
    rw [integral_mul_const, Z,Z,h0, sub_eq_add_neg _ (t*m), exp_add, exp_sub,
      exp_log (partitionFn_pos _ _ _ _ hl),exp_log (partitionFn_pos _ _ _ _ hl)]
    unfold partitionFn
    ring

theorem concentration (hl : ∀ i, 0 < l i) {t A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ u, |u| ≤ |t| → ∃ d, HasDerivAt (average J h r l g) d u ∧ |d| ≤ A) :
    let μ := gibbsMeasure J h r l
    let F := fun φ => exp (t*(M g φ - average J h r l g 0))
    Integrable F μ ∧ (∫ φ, F φ ∂μ) ≤ exp (A*t^2) := by
  obtain ⟨hi,he⟩ := tilted_moment J h r l g hl t (average J h r l g 0)
  exact ⟨hi,he.trans_le (exp_le_exp.mpr (taylor (log_deriv J h r l g hl) hu ha))⟩

end Laplace

end QuarticField
end
