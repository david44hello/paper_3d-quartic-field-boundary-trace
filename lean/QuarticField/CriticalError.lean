-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalBoundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open Cut Real

def remainder (B : ℝ) (R n : ℕ) :=
  3*B^2 * mesh n + 52 * ((R:ℝ)+1)^2 *
    (scale (mesh n) ^ 24 * exp (-(2*B)⁻¹ * scale (mesh n)))

theorem scale_pow {a : ℝ} (ha : 0 < a) : scale a ^ 24 = (a^6)⁻¹ := by
  have h4 : scale a ^ 4 = a⁻¹ := by
    rw [scale, ← Real.rpow_mul_natCast ha.le,
      show -(1/4 : ℝ) * (↑(4:ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [show 24 = (4:ℕ)*6 by norm_num, pow_mul, h4, inv_pow]

theorem scale_grows : Tendsto (fun n => scale (mesh n)) atTop atTop := by
  have ht : Tendsto (fun n => (mesh n) ^ (1/4 : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      Real.rpow_pos_of_pos (mesh_pos n) _⟩
    have h := mesh_small.rpow_const (p := (1/4 : ℝ)) (by right; norm_num)
    rwa [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] at h
  exact ht.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun n =>
    (Real.rpow_neg (mesh_pos n).le (1/4)).symm)

theorem remainder_small (R : ℕ) {B : ℝ} (hb : 0 < B) :
    Tendsto (remainder B R) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(24:ℕ)) (2*B)⁻¹ (by positivity)).comp scale_grows
  have hg := (mesh_small.const_mul (3*B^2)).add (ht.const_mul (52*((R:ℝ)+1)^2))
  simp only [Function.comp_def, Real.rpow_natCast, mul_zero, add_zero] at hg
  exact hg

theorem remainder_bound (B : ℝ) (R n s : ℕ) (ha : mesh n ≤ 1) :
    3*B^2 * mesh n + (mesh n ^ 4)⁻¹ *
      (2 * ((shell n s R).card:ℝ) * exp (-scale (mesh n) / (2*B))) ≤ remainder B R n := by
  have hp := mesh_pos n
  have hs : ((shell n s R).card : ℝ) ≤ 26 * ((width n R : ℝ) + 1)^2 := by
    exact_mod_cast shell_size n s R
  have hw : (width n R : ℝ) + 1 ≤ ((R:ℝ)+1) / mesh n := by
    rw [le_div_iff₀ hp]
    linarith only [physical n R,ha]
  have ht : ((shell n s R).card : ℝ) ≤ 26 * (((R:ℝ)+1) / mesh n)^2 :=
    hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) (by norm_num))
  rw [remainder, scale_pow hp, show -scale (mesh n)/(2*B) = -(2*B)⁻¹ * scale (mesh n) by ring]
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) (exp_pos _).le)
    (by positivity : 0 ≤ (mesh n ^ 4)⁻¹)) (le_of_eq ?_)
  field_simp
  ring

end Critical

end QuarticField
end
