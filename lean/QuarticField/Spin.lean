-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Second

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open LatticeGibbs.Quartic

variable {V : Type} [Fintype V]

theorem flip_weight (J : V → V → ℝ) (h r l : V → ℝ) (φ : V → ℝ) :
    weight J h r l (-φ) = weight J (-h) r l φ := by
  simp [weight, logWeight, mul_neg, neg_mul, show ∀ z : ℝ, (-z)^4 = z^4 by intro z; ring]

theorem flip_expect (J : V → V → ℝ) (h : V → ℝ) {a l : ℝ} (b : ℝ)
    (ha : 0 < a) (hl : 0 < l) (f : (V → ℝ) → ℝ) :
    (∫ φ, f (-φ) ∂volumeLaw J h a l b) = ∫ φ, f φ ∂volumeLaw J (-h) a l b := by
  let r : V → ℝ := fun _ => 6*a+a^3*b
  let l0 : V → ℝ := fun _ => l*a^3
  have hp : ∀ i, 0 < l0 i := fun _ => mul_pos hl (pow_pos ha _)
  have hz : partitionFn J h r l0 = partitionFn J (-h) r l0 := by
    unfold partitionFn
    rw [← integral_neg_eq_self (weight J h r l0) volume]
    simp only [flip_weight]
  unfold volumeLaw
  rw [integral_gibbsMeasure J h r l0 hp, integral_gibbsMeasure J (-h) r l0 hp,
    gibbsMean, gibbsMean, hz]
  rw [← integral_neg_eq_self (fun φ => weight J h r l0 φ * f (-φ)) volume]
  simp only [flip_weight, neg_neg]

theorem flip_mean (J : V → V → ℝ) (h : V → ℝ) {a l : ℝ} (b : ℝ)
    (ha : 0 < a) (hl : 0 < l) (i : V) :
    spinMean (volumeLaw J (-h) a l b) i = - spinMean (volumeLaw J h a l b) i := by
  simpa [spinMean, integral_neg] using (flip_expect J h b ha hl (fun φ => φ i)).symm

/-- The specific finite-volume instances of the published spin inequalities.
The quadratic coefficient can have either sign. The covariance comparison
is required even after a signed external-field tilt. -/
structure Comparisons (J : V → V → ℝ) (a l b : ℝ) : Prop where
  association : ∀ f g : V → ℝ, f ≤ g → ∀ i,
    spinMean (volumeLaw J f a l b) i ≤ spinMean (volumeLaw J g a l b) i
  griffiths : ∀ f : V → ℝ, 0 ≤ f → ∀ i,
    (∫ φ, φ i ^ 2 ∂volumeLaw J f a l b) * spinMean (volumeLaw J f a l b) i ≤
      ∫ φ, φ i ^ 3 ∂volumeLaw J f a l b
  domination : ∀ f : V → ℝ, ∀ i,
    (∫ φ, φ i ^ 2 ∂volumeLaw J f a l b) - (spinMean (volumeLaw J f a l b) i)^2 ≤
      ∫ φ, φ i ^ 2 ∂volumeLaw J 0 a l b

theorem mean_sq_le (J : V → V → ℝ) (h : V → ℝ) {a l : ℝ} (b : ℝ)
    (ha : 0 < a) (hl : 0 < l) (i : V) :
    (spinMean (volumeLaw J h a l b) i)^2 ≤ ∫ φ, φ i ^ 2 ∂volumeLaw J h a l b := by
  let μ := volumeLaw J h a l b
  let v := spinMean μ i
  have hp : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ fun _ => mul_pos hl (pow_pos ha _)
  have hi (k : ℕ) : Integrable (fun φ => φ i ^ k) μ :=
    integrable_coord_pow _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _)) i k
  have hj : Integrable (fun φ => φ i) μ := by simpa using hi 1
  have h := integral_mono ((hj.const_mul (2*v)).sub' (integrable_const (v^2)))
      (hi 2) (show (fun φ : V → ℝ => 2*v * φ i - v^2) ≤
        (fun φ => φ i ^ 2) from fun φ => by nlinarith [sq_nonneg (φ i - v)])
  rw [integral_sub (hj.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
  change 2*v*v - v^2 ≤ _ at h
  change v^2 ≤ _
  linarith

theorem upper [DecidableEq V] {J : V → V → ℝ} {h : V → ℝ} {a l b C : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (cap : FieldCap J h a)
    (comp : Comparisons J a l b) (i : V) :
    spinMean (volumeLaw J h a l b) i ≤ (1-gap l)/a := by
  let g : V → ℝ := fun i => |h i|
  have hg : 0 ≤ g := fun i => abs_nonneg _
  have hzero (j : V) : spinMean (volumeLaw J 0 a l b) j = 0 := by
    have eq := flip_mean J 0 b ha hl j
    rw [neg_zero] at eq
    linarith
  have hcap : FieldCap J g a := fun j => by simpa only [g, abs_abs] using cap j
  refine (comp.association h g (fun j => le_abs_self _) i).trans
    (max_mean ha hl hc hb small sym nn row hcap ?_ i)
  intro j
  have hpos := comp.association _ _ hg j
  rw [hzero] at hpos
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right (mean_sq_le J g b ha hl j) hpos).trans
    (comp.griffiths _ hg j)

end Cut

end QuarticField
end
