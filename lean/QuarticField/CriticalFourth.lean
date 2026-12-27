-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalTail
public import QuarticField.TranslateAverage
public import QuarticField.Penalty

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open Surface Cut LatticeGibbs.Quartic

variable {V : Type} [Fintype V] {J : V → V → ℝ} {a b l C : ℝ}

theorem fourth_site (four : Inputs.PairInequalities)
    (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l) (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (i : V) :
    (∫ φ, φ i ^ 4 ∂volumeLaw J 0 a l b) ≤ 3 * secondConstant l C ^ 2 / a^3 := by
  let μ := volumeLaw J 0 a l b
  have h := (four.four V J (fun _ => 6*a+a^3*b) (l*a^3) sym nn
    (mul_pos hl (pow_pos ha _)) i i i).2
  change (∫ φ, φ i^2 * (φ i * φ i) ∂μ) - (∫ φ, φ i^2 ∂μ) * (∫ φ, φ i * φ i ∂μ)
    ≤ 2 * (∫ φ, φ i * φ i ∂μ) * (∫ φ, φ i * φ i ∂μ) at h
  have expand (x : ℝ) : x ^ 2 * (x * x) = x^4 := by ring
  simp_rw [expand] at h
  simp only [← sq] at h
  have hn : 0 ≤ ∫ φ, φ i ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ hn (max_second ha ha1 hl hc hb sym nn row i) 2
  rw [div_pow, mul_pow, Real.sq_sqrt ha.le, ← pow_succ, show (2:ℕ)+1 = 3 by norm_num] at h2
  change (∫ φ, φ i ^ 4 ∂μ) ≤ _
  rw [mul_div_assoc]
  linarith only [h, h2]

variable {I : Type} [Fintype I] [Nonempty I]

theorem fourth_local (four : Inputs.PairInequalities)
    (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l) (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (u : I → V) :
    (∫ φ, mean (fun i => φ (u i)) ^ 4 ∂volumeLaw J 0 a l b) ≤
      3 * secondConstant l C ^ 2 / a^3 := by
  let μ := volumeLaw J 0 a l b
  have hpos : ∀ _ : V, 0 < l*a^3 := fun _ => mul_pos hl (pow_pos ha _)
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (fun φ => φ (u i) ^ 4) μ :=
    integrable_coord_pow _ _ _ _ hpos _ _
  have hμ : Integrable (fun φ => mean (fun i => φ (u i)) ^ 4) μ :=
    power_integrable _ _ _ _ hpos _ _
  refine (integral_mono hμ ((integrable_finsetSum _ hi).div_const _)
    (fun φ => mean_fourth (fun i => φ (u i)))).trans ?_
  rw [integral_div, integral_finsetSum _ hi]
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn, mul_comm _ (Fintype.card I : ℝ), ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => fourth_site four ha ha1 hl hc hb sym nn row (u i)

end Critical

end QuarticField
end
