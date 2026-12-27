-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Equation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open LatticeGibbs.Quartic

/-- The safety margin depends on the quartic coupling alone. -/
def gap (l : ℝ) : ℝ := min (1/2) (l/48)

theorem gap_pos {l : ℝ} (hl : 0 < l) : 0 < gap l := lt_min (by norm_num) (by positivity)

theorem cubic {u a l C missing : ℝ} (hl : 0 < l) (ha : 0 < a) (hc : 0 ≤ C)
    (small : 8 * (1+C) * a ≤ l) (hm : 0 ≤ missing) (hm6 : missing ≤ 6)
    (h : 4*l*u^3 ≤ a + C*a*u + missing * (1-u)) :
    u ≤ 1 - gap l := by
  by_contra! hx
  have hu : 1/2 < u := by linarith [show gap l ≤ 1/2 from min_le_left _ _]
  have hu0 : 0 < u := by linarith
  have hcu : l * u ≤ 4*l*u^3 := by
    have h0 : 0 ≤ 4*u^2 - 1 := by nlinarith
    linarith only [mul_nonneg (mul_pos hl hu0).le h0]
  have hbound : missing * (1-u) ≤ l / 8 := by
    have he : 1-u ≤ l/48 := by linarith [show gap l ≤ l/48 from min_le_right _ _]
    exact (mul_le_mul_of_nonneg_left he hm).trans
      (by linarith [mul_le_mul_of_nonneg_right hm6 hl.le])
  have hsmall : a + C*a*u ≤ l*u/4 := by
    linarith only [mul_le_mul_of_nonneg_right small hu0.le,
      mul_lt_mul_of_pos_right hu ha, mul_nonneg (mul_nonneg hc ha.le) hu0.le]
  linarith only [hl, hcu, h, hsmall, hbound, mul_lt_mul_of_pos_left hu hl]

variable {V : Type} [Fintype V]

/-- In counting coordinates each omitted bond supplies at most one unit
of linear field when its exterior value is at most 1/a. -/
def FieldCap (J : V → V → ℝ) (h : V → ℝ) (a : ℝ) : Prop :=
  ∀ i, |h i| ≤ a + (6 - (∑ j, J i j) / a)

/-- The upper bound at a maximal site using the cubic instance of
Griffiths comparison. It allows any sign of the bare quadratic coefficient. -/
theorem max_mean [DecidableEq V] {J : V → V → ℝ} {h : V → ℝ} {a l b C : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (cap : FieldCap J h a)
    (h3 : ∀ i, spinMean (volumeLaw J h a l b) i ^ 3 ≤
      ∫ φ, φ i ^ 3 ∂volumeLaw J h a l b) :
    ∀ i, spinMean (volumeLaw J h a l b) i ≤ (1-gap l)/a := by
  intro x
  let μ := volumeLaw J h a l b
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (spinMean μ)
    ⟨x, Finset.mem_univ _⟩
  refine le_trans (hi x (Finset.mem_univ _)) ?_
  let v := spinMean μ i
  let s := ∑ j, J i j
  let u := a * v
  have hpos : 0 ≤ 1-gap l := by linarith [show gap l ≤ 1/2 from min_le_left _ _]
  by_cases hv : v ≤ 0
  · exact hv.trans (div_nonneg hpos ha.le)
  have hu : 0 ≤ u := mul_nonneg ha.le (le_of_not_ge hv)
  have hsn : 0 ≤ s := Finset.sum_nonneg fun j _ => nn i j
  have hs : s / a ≤ 6 := (div_le_iff₀ ha).mpr (row i)
  have hsum : ∑ j, J i j * spinMean μ j ≤ s * v := by
    unfold s
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (nn i j)
  have eq : 4*(l*a^3) * (∫ φ, φ i ^ 3 ∂μ) =
      h i - (6*a+a^3*b)*v + ∑ j, J i j * spinMean μ j :=
    motion J h (fun _ => 6*a+a^3*b) (fun _ => l*a^3) sym (fun _ => by positivity) i
  have hh : h i ≤ a + (6 - s/a) := (le_abs_self _).trans (cap i)
  have hmu : 4*l*u^3 ≤ a + C*a*u + (6-s/a)*(1-u) := by
    have half := mul_le_mul_of_nonneg_left (h3 i) (show 0 ≤ 4*(l*a^3) by positivity)
    change 4*(l*a^3)*v^3 ≤ 4*(l*a^3)*(∫ φ, φ i ^ 3 ∂μ) at half
    have hcub := mul_le_mul_of_nonneg_right hb (mul_nonneg ha.le hu)
    have hsu : s/a * u = s*v := by unfold u; field_simp
    rw [mul_sub (6-s/a), mul_one, sub_mul 6 (s/a), hsu]
    unfold u at *
    linarith only [hcub, hh, hsum, eq, half]
  rw [le_div_iff₀ ha, mul_comm]
  exact cubic hl ha hc small (by linarith : 0 ≤ 6-s/a)
    (by linarith [div_nonneg hsn ha.le]) hmu

end Cut

end QuarticField
end
