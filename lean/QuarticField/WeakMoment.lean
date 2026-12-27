-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FullContinuation
public import QuarticField.Exponential

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Weak
open Real
variable {P : ℕ → State} {Q : State} {D F : Field → ℝ} {B : ℝ}

def Local (D : Field → ℝ) := Measurable D ∧
  ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y →
    LocalConvergence X Y → Tendsto (fun i => D (X i)) atTop (𝓝 (D Y))

def cap (D : Field → ℝ) (k : ℝ) (X : Field) := min (D X) k

theorem cap_obs (hd : Local D) (hp : ∀ X, 0 ≤ D X) {k : ℝ} (hk : 0 ≤ k) :
    ContinuousObservable (cap D k) := by
  refine ⟨hd.1.min measurable_const, ⟨k, fun X => ?_⟩, ?_⟩
  · rw [cap,abs_of_nonneg (le_min (hp X) hk)]
    exact min_le_right _ _
  · exact fun X Y hx hy h => (hd.2 X Y hx hy h).min tendsto_const_nhds

theorem obs_int {P : State} (hf : ContinuousObservable F) : Integrable F P.toMeasure := by
  obtain ⟨M,hM⟩ := hf.2.1
  exact Integrable.of_bound hf.1.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM _)

theorem moment_limit (h : LocalWeak P Q) (hd : Local D) (hp : ∀ X, 0 ≤ D X)
    (hb : ∀ᶠ n in atTop, Integrable D (P n).toMeasure ∧ expectation (P n) D ≤ B) :
    Integrable D Q.toMeasure ∧ expectation Q D ≤ B := by
  have he (k : ℕ) : expectation Q (cap D k) ≤ B := by
    have hc := cap_obs hd hp (Nat.cast_nonneg k)
    refine le_of_tendsto (h.2.2 _ hc) ?_
    filter_upwards [hb] with n hn
    exact (integral_mono (obs_int hc) hn.1 (fun x => min_le_left _ _)).trans hn.2
  have hB : 0 ≤ B := (integral_nonneg (μ := Q.toMeasure)
    (show ∀ x, 0 ≤ cap D (↑(0:ℕ)) x from fun x => le_min (hp x) (Nat.cast_nonneg _))).trans (he 0)
  let u := fun (k : ℕ) X => ENNReal.ofReal (cap D k X)
  have hu (k) : Measurable (u k) := (cap_obs hd hp (Nat.cast_nonneg k)).1.ennreal_ofReal
  have hm : Monotone u := fun _ _ h X =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have heq (X) : ENNReal.ofReal (D X) = ⨆ k, u k X := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_gt (D X)
      exact le_iSup_of_le k (by unfold u cap; rw [min_eq_left hk.le])
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hi : (∫⁻ X, ENNReal.ofReal (D X) ∂Q.toMeasure) ≤ ENNReal.ofReal B := by
    simp_rw [heq]
    rw [lintegral_iSup hu hm]
    refine iSup_le fun k => ?_
    have ha : 0 ≤ᵐ[Q.toMeasure] cap D k := ae_of_all _ fun x => le_min (hp x) (Nat.cast_nonneg _)
    exact (ofReal_integral_eq_lintegral_ofReal (obs_int (cap_obs hd hp (Nat.cast_nonneg k))) ha).symm.trans_le
      (ENNReal.ofReal_le_ofReal (he k))
  have ha : 0 ≤ᵐ[Q.toMeasure] D := ae_of_all _ hp
  have hi' : Integrable D Q.toMeasure :=
    ⟨hd.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ha).mpr
      (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hi' ha).trans_le hi)⟩

theorem times (hf : ContinuousObservable F) {Q : State} (hd : Integrable D Q.toMeasure) :
    Integrable (fun X => D X*F X) Q.toMeasure := by
  obtain ⟨M,hM⟩ := hf.2.1
  have h := hd.bdd_mul hf.1.aestronglyMeasurable (c := M) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)
  simpa only [mul_comm] using h

theorem trunc_error {M k : ℝ} (hk : 0 < k) (hp : ∀ x, 0 ≤ D x)
    (hd : Local D) (hf : ContinuousObservable F) (hm : ∀ X, |F X| ≤ M)
    (hi : Integrable (fun X => D X ^ 2) Q.toMeasure)
    (hb : (∫ X, D X ^ 2 ∂Q.toMeasure) ≤ B) :
    |(∫ X, D X*F X ∂Q.toMeasure) - (∫ X, cap D k X * F X ∂Q.toMeasure)| ≤ M*B/k := by
  have hM := (abs_nonneg _).trans (hm 0)
  have hi' := ((memLp_two_iff_integrable_sq hd.1.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have he (X) : ‖D X*F X - cap D k X * F X‖ ≤ M * D X^2/k := by
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, cap]
    rcases le_total (D X) k with hx|hx
    · rw [min_eq_left hx, sub_self, abs_zero,zero_mul]; positivity
    · rw [min_eq_right hx, abs_of_nonneg (sub_nonneg.mpr hx)]
      refine (mul_le_mul_of_nonneg_left (hm X) (sub_nonneg.mpr hx)).trans ?_
      rw [le_div_iff₀ hk]
      linarith only [mul_nonneg hM (sq_nonneg (D X-k/2)),mul_nonneg hM (sq_nonneg k)]
  have hh := norm_integral_le_of_norm_le ((hi.const_mul M).div_const k) (ae_of_all _ he)
  rw [Real.norm_eq_abs, integral_sub (times hf hi') (times hf (obs_int (cap_obs hd hp hk.le))),
    integral_div, integral_const_mul] at hh
  exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hM) hk.le)

end Weak

end QuarticField
end
