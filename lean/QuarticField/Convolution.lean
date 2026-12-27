-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Coarse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Geometry
open Finset

theorem triangle {n s : ℕ} (x y z : Torus n s) :
    distance x z ≤ distance x y + distance y z := by
  have h (i : Fin 3) : axis (x i - z i) ≤ axis (x i - y i) + axis (y i - z i) := by
    simpa only [sub_add_sub_cancel] using axis_add (x i - y i) (y i - z i)
  refine Real.sqrt_le_iff.mpr
    ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  calc
    _ ≤ ∑ i, (axis (x i - y i) + axis (y i - z i)) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (axis_nonneg _) (h i) _
    _ ≤ _ := by
      simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, sq_distance]
      have he : ∑ i, axis (x i - y i) * axis (y i - z i) ≤ distance x y * distance y z :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      unfold sqDist
      linarith only [he]

end Geometry
namespace Surface
open Finset Real
variable {I : Type} [Fintype I]

/-- Integrate a reciprocal up to r and an inverse square beyond r.
The identity accounts for the annulus at radius exactly r once. -/
theorem split_sum {m b : I → ℝ} {a r R D : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hrR : r ≤ R) (hd : 0 ≤ D)
    (hl : ∀ i, a ≤ b i) (hu : ∀ i, b i ≤ R)
    (mass : ∀ t, ballMass m b t ≤ D * t^2) :
    (∑ i, m i / (b i * max r (b i))) ≤ 2*D*(1 + (log R - log r)) := by
  have hr := ha.trans_le har
  have h0 (u v : ℝ) (hp : 0 < u) (huv : u ≤ v) :
      D*u^2 * (1 / u^1 - 1 / v^1) ≤ D*v - D*u := by
    have hv := hp.trans_le huv
    rw [pow_one, pow_one]
    field_simp
    nlinarith [mul_nonneg hd (sq_nonneg (v-u))]
  have h1 := trunc_bound (G := fun u => D*u) 1 ha har (fun t _ _ => mass t) h0
  have h2 := log_sum hr hrR hd (fun i => le_max_left r (b i))
    (fun i => max_le hrR (hu i)) (fun t h _ => by
      simpa only [ballMass, max_le_iff, h, true_and] using mass t)
  have eq : (∑ i, m i / (b i * max r (b i))) =
      (truncated m b 1 a - truncated m b 1 r) / r + ∑ i, m i / max r (b i)^2 := by
    unfold truncated
    rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [max_eq_right (hl i), pow_one, pow_one]
    have hbi := ha.trans_le (hl i)
    rcases le_total r (b i) with hi|hi
    · rw [max_eq_right hi, sub_self, zero_div, zero_add, sq]
    · rw [max_eq_left hi]
      field_simp
      ring
  have h3 : (truncated m b 1 a - truncated m b 1 r) / r ≤ D := by
    rw [div_le_iff₀ hr]
    linarith only [h1, mul_nonneg hd ha.le]
  rw [eq]
  linarith only [h2, h3]

theorem mixed_pair {r b c f g C : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : r ≤ b+c)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hu : f*b ≤ C) (hv : g*c ≤ C) :
    f*g ≤ 2*C^2 * (1/(b*max r b) + 1/(c*max r c)) := by
  have hC := (mul_nonneg hf hb.le).trans hu
  have hm : f*g * (b*c) ≤ C^2 := by
    linarith only [mul_le_mul hu hv (mul_nonneg hg hc.le) hC]
  rw [mul_add]
  have h1 := hb.trans_le (le_max_right r b)
  have h2 := hc.trans_le (le_max_right r c)
  rcases le_total b c with he|he
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (mul_pos hb h1)]
    have hh : max r b ≤ 2*c := max_le (by linarith) (by linarith)
    linarith only [hm, mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hf hg) hb.le)]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (mul_pos hc h2)]
    have hh : max r c ≤ 2*b := max_le (by linarith) (by linarith)
    linarith only [hm, mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hf hg) hc.le)]

theorem mixed_sum {m b c f g : I → ℝ} {a r R D C : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hrR : r ≤ R) (hd : 0 ≤ D)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, a ≤ b i) (hc : ∀ i, a ≤ c i)
    (hb' : ∀ i, b i ≤ R) (hc' : ∀ i, c i ≤ R) (hr : ∀ i, r ≤ b i + c i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, f i*b i ≤ C)
    (hv : ∀ i, g i*c i ≤ C)
    (mb : ∀ t, ballMass m b t ≤ D * t^2) (mc : ∀ t, ballMass m c t ≤ D * t^2) :
    ∑ i, m i * f i * g i ≤ 8*C^2*D*(1 + (log R - log r)) := by
  have h1 := split_sum ha har hrR hd hb hb' mb
  have h2 := split_sum ha har hrR hd hc hc' mc
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2*C^2)) (le_of_eq (by ring)))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := mixed_pair (ha.trans_le (hb i)) (ha.trans_le (hc i)) (hr i)
    (hf i) (hg i) (hu i) (hv i)
  exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left he (hm i)).trans_eq (by ring))

end Surface

end QuarticField
end
