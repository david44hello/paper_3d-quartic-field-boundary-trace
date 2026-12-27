-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Finset Real

/-- A finite version of Stieltjes summation. It suffices to bound each
increment between consecutive breakpoints, including the two endpoints. -/
theorem increments (T : Finset ℝ) (F G : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → (∀ w ∈ T, w ≤ u ∨ v ≤ w) →
      F u - F v ≤ G v - G u) : F a - F b ≤ G b - G a := by
  suffices aux : ∀ (S : Finset ℝ) (u v : ℝ), a ≤ u → u ≤ v → v ≤ b →
      (∀ w ∈ T, u < w → w < v → w ∈ S) → F u - F v ≤ G v - G u from
    aux T a b le_rfl hab le_rfl (fun _ h _ _ => h)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u v h1 h2 h3 hs
    apply h u v h1 h2 h3
    intro w hw
    by_contra! hh
    exact Finset.notMem_empty _ (hs w hw hh.1 hh.2)
  | @insert t S _ ih =>
    intro u v h1 h2 h3 hs
    have step (x y : ℝ) (hx : u ≤ x) (hy : y ≤ v) (hxy : x ≤ y) (ht : t ≤ x ∨ y ≤ t) :
        F x - F y ≤ G y - G x := by
      apply ih x y (h1.trans hx) hxy (hy.trans h3)
      intro w hw h1' h2'
      refine (mem_insert.mp (hs w hw (hx.trans_lt h1') (h2'.trans_le hy))).resolve_left ?_
      rintro rfl
      exact ht.elim (not_le.mpr h1') (not_le.mpr h2')
    by_cases ht : t ≤ u ∨ v ≤ t
    · exact step u v le_rfl le_rfl h2 ht
    push Not at ht
    linarith only [step u t le_rfl ht.2.le ht.1.le (.inr le_rfl),
      step t v ht.1.le le_rfl ht.2.le (.inl le_rfl)]

variable {I : Type} [Fintype I]

def ballMass (m r : I → ℝ) (t : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => r i ≤ t), m i

def truncated (m r : I → ℝ) (p : ℕ) (t : ℝ) := ∑ i, m i / max t (r i) ^ p

theorem layer {m r : I → ℝ} (p : ℕ) (u v : ℝ)
    (huv : u ≤ v) (hgap : ∀ i, r i ≤ u ∨ v ≤ r i) :
    truncated m r p u - truncated m r p v = ballMass m r u * (1 / u^p - 1 / v^p) := by
  unfold truncated ballMass
  rw [← sum_sub_distrib, sum_mul, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : r i ≤ u
  · rw [ite_eq_left hi, max_eq_left hi, max_eq_left (hi.trans huv)]
    ring
  have hb := (hgap i).resolve_left hi
  rw [ite_eq_right hi, max_eq_right (huv.trans hb), max_eq_right hb, sub_self]

theorem trunc_bound {m r : I → ℝ} {a b D : ℝ} {G : ℝ → ℝ} (p : ℕ)
    (ha : 0 < a) (hab : a ≤ b)
    (mass : ∀ t, a ≤ t → t ≤ b → ballMass m r t ≤ D * t^2)
    (h : ∀ u v, 0 < u → u ≤ v →
      D * u^2 * (1 / u^p - 1 / v^p) ≤ G v - G u) :
    truncated m r p a ≤ truncated m r p b + (G b - G a) := by
  rw [← sub_le_iff_le_add']
  refine increments (Finset.univ.image r) _ _ hab ?_
  intro u v hu hv hvb hgap
  have hpos := ha.trans_le hu
  rw [layer p u v hv (fun i => hgap _ (mem_image_of_mem r (Finset.mem_univ i)))]
  refine le_trans (mul_le_mul_of_nonneg_right (mass u hu (hv.trans hvb))
    (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hv p))))
    (h u v hpos hv)

theorem log_increment {D u v : ℝ} (hD : 0 ≤ D) (hu : 0 < u) (huv : u ≤ v) :
    D*u^2 * (1 / u^2 - 1 / v^2) ≤ 2*D*log v - 2*D*log u := by
  have hv := hu.trans_le huv
  have hz := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at hz
  have he : D*u^2 * (1 / u^2 - 1 / v^2) = D * (1 - (u/v)^2) := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hz hD, mul_nonneg hD (sq_nonneg (1 - u/v))]

theorem log_sum {m r : I → ℝ} {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hr : ∀ i, a ≤ r i) (hb : ∀ i, r i ≤ b)
    (mass : ∀ t, a ≤ t → t ≤ b → ballMass m r t ≤ D * t^2) :
    (∑ i, m i / r i ^ 2) ≤ D + 2*D*(log b - log a) := by
  have h := trunc_bound (G := fun u => 2*D*log u) 2 ha hab mass
    (fun _ _ hu hv => log_increment hD hu hv)
  have hs : ballMass m r b = ∑ i, m i := by
    unfold ballMass
    rw [filter_true_of_mem (fun i _ => hb i)]
  have hm := mass b hab le_rfl
  rw [hs] at hm
  have hv := (div_le_iff₀ (pow_pos (ha.trans_le hab) 2)).mpr hm
  unfold truncated at h
  simp only [max_eq_right (hr _), max_eq_left (hb _)] at h
  rw [← Finset.sum_div] at h
  linarith only [h, hv]

theorem linear_sum {m r : I → ℝ} {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hr : ∀ i, a ≤ r i) (hb : ∀ i, r i ≤ b)
    (mass : ∀ t, a ≤ t → t ≤ b → ballMass m r t ≤ D * t^2) :
    (∑ i, m i / r i) ≤ 2*D*b := by
  have hi (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
      D*u^2 * (1 / u^1 - 1 / v^1) ≤ D*v - D*u := by
    have hv := hu.trans_le huv
    rw [pow_one, pow_one]
    field_simp
    nlinarith [mul_nonneg hD (sq_nonneg (v-u))]
  have h := trunc_bound (G := fun u => D*u) 1 ha hab mass hi
  have hm := mass b hab le_rfl
  unfold ballMass at hm
  rw [filter_true_of_mem (fun i _ => hb i), pow_two, ← mul_assoc] at hm
  have hv := (div_le_iff₀ (ha.trans_le hab)).mpr hm
  unfold truncated at h
  simp only [pow_one, max_eq_right (hr _), max_eq_left (hb _)] at h
  rw [← Finset.sum_div] at h
  linarith only [h, hv, mul_nonneg hD ha.le]

/-- If each observation site is at least δ from x in the regularized
metric, the squared-kernel surface integral has logarithmic growth. -/
theorem square_surface {m r f : I → ℝ} {δ R D C : ℝ} (ha : 0 < δ) (hab : δ ≤ R)
    (hD : 0 ≤ D) (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, δ ≤ r i) (hb : ∀ i, r i ≤ R)
    (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, f i * r i ≤ C)
    (mass : ∀ t, δ ≤ t → t ≤ R → ballMass m r t ≤ D * t^2) :
    (∑ i, m i * f i * f i) ≤ C^2 * (D + 2*D*(log R - log δ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_sum ha hab hD hr hb mass) (sq_nonneg C))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp := ha.trans_le (hr i)
  have hh := pow_le_pow_left₀ (mul_nonneg (hf i) hp.le) (hc i) 2
  rw [mul_pow] at hh
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp _)]
  linarith only [mul_le_mul_of_nonneg_left hh (hm i)]

end Surface

end QuarticField
end
