-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Testing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Real

/-- The two interpolation exponents needed in Sections 4 and 9. -/
theorem interpolate {v C k ρ : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ k)
    (hp : 0 < ρ) (h1 : ρ ≤ 1)
    (hd : v ≤ C / ρ) (hl : v ≤ C * k * (1 + |log ρ|)) :
    v ≤ 4 * C * √k * ρ ^ (-(3/4 : ℝ)) ∧
    v ≤ 4 * C * k ^ (1/3 : ℝ) * ρ ^ (-(3/4 : ℝ)) := by
  let t := ρ ^ (-(1/4 : ℝ))
  have ht : 0 < t := rpow_pos_of_pos hp _
  have hlog := log_le_sub_one_of_pos ht
  rw [show log t = -(1/4 : ℝ) * log ρ from log_rpow hp _] at hlog
  have hneg := log_nonpos hp.le h1
  have ht1 : 1 ≤ t := by linarith
  have hu : 1 + |log ρ| ≤ 4 * t := by rw [abs_of_nonpos hneg]; linarith
  have ht4 : t^4 = ρ⁻¹ := by
    unfold t
    rw [← rpow_mul_natCast hp.le, show -(1/4 : ℝ) * ↑(4:ℕ) = -1 by norm_num, rpow_neg_one]
  have ht3 : t^3 = ρ ^ (-(3/4 : ℝ)) := by
    unfold t
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hA : v ≤ 4 * C * t^4 := by
    rw [ht4, ← div_eq_mul_inv]
    exact hd.trans (by gcongr; linarith)
  have hB : v ≤ 4 * C * k * t := by
    exact hl.trans ((mul_le_mul_of_nonneg_left hu (mul_nonneg hc hk)).trans_eq (by ring))
  rw [← ht3]
  have main (s : ℝ) (hs : 0 ≤ s) (he : t ≤ s ∨ k ≤ s*t^2) :
      v ≤ 4 * C * s * t^3 := by
    rcases he with he | he
    · exact hA.trans (by
        rw [show 4*C*t^4 = 4*C*t*t^3 by ring]
        gcongr)
    exact hB.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*C)) ht.le).trans_eq (by ring))
  constructor
  · refine main _ (sqrt_nonneg k) (or_iff_not_imp_left.mpr fun hn => ?_)
    calc
      k = √k * √k := (mul_self_sqrt hk).symm
      _ ≤ √k * t^2 := mul_le_mul_of_nonneg_left
        ((le_of_not_ge hn).trans (by nlinarith)) (sqrt_nonneg k)
  · let s := k ^ (1/3 : ℝ)
    have hs : 0 ≤ s := rpow_nonneg hk _
    refine main _ hs (or_iff_not_imp_left.mpr fun hn => ?_)
    calc
      k = s * s^2 := by
        rw [← pow_succ', show s^3 = k from ?_]
        unfold s
        rw [← rpow_mul_natCast hk, show (1/3 : ℝ) * ↑(3:ℕ) = 1 by norm_num, rpow_one]
      _ ≤ s * t^2 := by gcongr; exact le_of_not_ge hn

/-- The divergent part of the cubic integral cancels out of the
potential. The two losses left here are a diagonal deficit and a bounded
integral error. The bond deficit from zero pinning can only help. -/
theorem cancel {a l b c K G d B S R : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hr : R ≤ 6*a) (hc : c - G ≤ d)
    (hs : a^3 * S ≤ a^3 * B + K) :
    a^3 * (1 + b - 12*l*d - 96*l^2*K) ≤
      6*a + a^3 * (1+b + (-12*l*c + 96*l^2*a^3*B)) +
      12*(l*a^3)*G - (R + 96*(l*a^3)^2*S) := by
  linarith only [hr, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 12*l*a^3),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 96*l^2*a^3)]

/-- In the near-diagonal estimate an arbitrarily small threshold may
be used. The loss is uniform over meshes and surface locations. -/
theorem short_range (c C : ℝ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ ∀ k r g : ℝ, 0 < k → 0 < r → r ≤ η / k →
      c/r - C*k - C*k*(1 + log (1/(k*r))) ≤ g → (c/2)/r ≤ g := by
  have hlim : Tendsto (fun u : ℝ => C * (2*u - u*log u)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hi.const_mul 2).sub (Real.continuous_mul_log.continuousAt.tendsto.comp hi)).const_mul C)
  obtain ⟨δ, hδ, h⟩ := (Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c/2))))
  refine ⟨min (δ/2) (1/8), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro k r g hk hr hb hg
  have hkr : k*r ≤ δ/2 := by rw [mul_comm]; exact ((le_div_iff₀ hk).mp hb).trans (min_le_left _ _)
  have hpos : 0 < k*r := mul_pos hk hr
  have hd : dist (k*r) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  have hm : C*(2*(k*r) - k*r*log (k*r)) < c/2 := h ⟨hd, hpos⟩
  rw [one_div, log_inv] at hg
  apply (div_le_iff₀ hr).mpr
  have hz := mul_le_mul_of_nonneg_right hg hr.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hr.ne'] at hz
  linarith only [hz, hm]

end Surface

end QuarticField
end
