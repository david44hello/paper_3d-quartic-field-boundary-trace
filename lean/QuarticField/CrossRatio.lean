-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison

/-- Four-density form of the cross-ratio bound. Keeping it multiplicative
allows marginalization without dividing by a density. -/
def Cross {X Y : Type*} (p : X → Y → ℝ) (C : ℝ) :=
  ∀ x x' y y', p x y * p x' y' ≤ C * (p x y' * p x' y)

variable {X Y Z : Type*} {p : X → Y → ℝ} {C : ℝ}

theorem Cross.flip (h : Cross p C) : Cross (fun y x => p x y) C := by
  intro y y' x x'
  simpa only [mul_comm (p x' y) (p x y')] using h x x' y y'

theorem Cross.log_bound (h : Cross p (Real.exp C)) (hp : ∀ x y, 0 < p x y)
    (x x' : X) (y y' : Y) :
    |Real.log (p x y * p x' y' / (p x y' * p x' y))| ≤ C := by
  have ha := mul_pos (hp x y) (hp x' y')
  have hb := mul_pos (hp x y') (hp x' y)
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv, inv_div]
    exact (Real.log_le_iff_le_exp (div_pos hb ha)).mpr ((div_le_iff₀ ha).mpr (h x x' y' y))
  · exact (Real.log_le_iff_le_exp (div_pos ha hb)).mpr ((div_le_iff₀ hb).mpr (h x x' y y'))

/-- Integrate the same extra coordinate on the two sides of each
comparison, first for x and then independently for x'. -/
theorem integrate [MeasurableSpace Z] (μ : Measure Z) {p : X × Z → Y → ℝ}
    (h : Cross p C) (hi : ∀ x y, Integrable (fun z => p (x,z) y) μ) :
    Cross (fun x y => ∫ z, p (x,z) y ∂μ) C := by
  intro x x' y y'
  have point (z' : Z) :
      (∫ z, p (x,z) y ∂μ) * p (x',z') y' ≤
        C * ((∫ z, p (x,z) y' ∂μ) * p (x',z') y) := by
    rw [← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
    exact integral_mono ((hi _ _).mul_const _) (((hi _ _).mul_const _).const_mul _)
      (fun z => h (x,z) (x',z') y y')
  rw [← integral_const_mul (∫ z, p (x,z) y ∂μ),
    ← integral_const_mul (∫ z, p (x,z) y' ∂μ), ← integral_const_mul C]
  exact integral_mono ((hi _ _).const_mul _) (((hi _ _).const_mul _).const_mul _) point

/-- Cancellation of exterior and normalization factors. -/
theorem Cross.scale (h : Cross p C) {f : X → ℝ} {g : Y → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    Cross (fun x y => f x * p x y * g y) C := by
  intro x x' y y'
  have ha := mul_le_mul_of_nonneg_left (h x x' y y')
    (mul_nonneg (mul_nonneg (hf x) (hf x')) (mul_nonneg (hg y) (hg y')))
  linarith only [ha]

/-- A cut that retains at least a fraction r of the integral in each
entry adds at most the multiplicative cost r⁻². -/
theorem Cross.cut (h : Cross p C) (hc : 0 ≤ C)
    {q : X → Y → ℝ} {r : ℝ} (hr : 0 < r) (hp : ∀ x y, 0 ≤ p x y)
    (hl : ∀ x y, r * p x y ≤ q x y) (hu : ∀ x y, q x y ≤ p x y) :
    Cross q (C / r^2) := by
  intro x x' y y'
  have hq (u v) := (mul_nonneg hr.le (hp u v)).trans (hl u v)
  have hlo := mul_le_mul (hl x y') (hl x' y) (mul_nonneg hr.le (hp _ _)) (hq _ _)
  refine (mul_le_mul (hu x y) (hu x' y') (hq _ _) (hp _ _)).trans ((h _ _ _ _).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr _)]
  linarith only [mul_le_mul_of_nonneg_left hlo hc]

/-- Telescoping along successive changes of disjoint pieces.
The intermediate densities are strictly positive on the closed cube. -/
theorem path {x : ℕ → X} (hp : ∀ u v, 0 < p u v)
    (n : ℕ) (h : ∀ i < n, ∀ y y',
      p (x i) y * p (x (i+1)) y' ≤ C * (p (x i) y' * p (x (i+1)) y)) (y y' : Y) :
    p (x 0) y * p (x n) y' ≤ C^n * (p (x 0) y' * p (x n) y) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have first := ih fun i hi => h i (by omega)
    have last := h n (Nat.lt_succ_self _) y y'
    have hmul := mul_le_mul first last (mul_pos (hp _ _) (hp _ _)).le
      ((mul_pos (hp _ _) (hp _ _)).le.trans first)
    apply le_of_mul_le_mul_right _ (mul_pos (hp (x n) y') (hp (x n) y))
    rw [pow_succ]
    linarith only [hmul]

/-- For each fixed pair of exterior values, normalizing the two interior
densities preserves the same factor. -/
theorem Cross.normalize [MeasurableSpace X] (h : Cross p C) (μ : Measure X)
    (hi : ∀ y, Integrable (fun x => p x y) μ) (hz : ∀ y, 0 < ∫ x, p x y ∂μ)
    (x : X) (y y' : Y) :
    p x y / (∫ u, p u y ∂μ) ≤ C * (p x y' / (∫ u, p u y' ∂μ)) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (hz y) (hz y'), mul_assoc,
    ← integral_const_mul, ← integral_const_mul (p x y'), ← integral_const_mul C]
  exact integral_mono ((hi _).const_mul _) (((hi _).const_mul _).const_mul _)
    (fun u => h x u y y')

theorem compare_mixtures [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hi : Integrable f μ) (hj : Integrable f ν)
    (h : ∀ y z, f y ≤ C * f z) :
    (∫ y, f y ∂μ) ≤ C * ∫ z, f z ∂ν := by
  have hx (y) : f y ≤ C * ∫ z, f z ∂ν := by
    have hv := integral_mono (integrable_const (f y)) (hj.const_mul C) (h y)
    simpa [integral_const_mul] using hv
  simpa using integral_mono hi (integrable_const _) hx

end Comparison

end QuarticField
end
