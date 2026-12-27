-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Average

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open LatticeGibbs.Quartic PeriodicMass Threshold

variable {I V : Type} [Fintype I] [Nonempty I]

def mean (f : I → ℝ) := (∑ i, f i) / Fintype.card I

theorem mean_sq (f : I → ℝ) : mean f ^ 2 ≤ mean (fun i => f i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean, mean, div_pow, div_le_div_iff₀ (pow_pos hi _) hi]
  linarith only [mul_le_mul_of_nonneg_right h hi.le]

theorem mean_fourth (f : I → ℝ) : mean f ^ 4 ≤ mean (fun i => f i ^ 4) := by
  have h := (pow_le_pow_left₀ (sq_nonneg _) (mean_sq f) 2).trans (mean_sq (fun i => f i ^ 2))
  simpa only [← pow_mul] using h

omit [Nonempty I] in
theorem power_integrable [Fintype V] (J : V → V → ℝ) (h r l : V → ℝ)
    (hl : ∀ i, 0 < l i) (x : I → V) (d : ℕ) :
    Integrable (fun φ => mean (fun i => φ (x i)) ^ d) (gibbsMeasure J h r l) := by
  let P : MvPolynomial V ℝ :=
    MvPolynomial.C ((Fintype.card I : ℝ)⁻¹) * ∑ i, MvPolynomial.X (x i)
  convert integrable_eval J h r l hl (P ^ d) using 1
  funext φ
  simp [P, mean, div_eq_mul_inv, mul_comm]

variable {n s : ℕ}
theorem translated_mean (u : I → Torus n s) (φ : Torus n s → ℝ) :
    mean (fun z => mean (fun i => φ (z + u i))) = mean φ := by
  unfold mean
  rw [← Finset.sum_div, Finset.sum_comm]
  have hh (i : I) : (∑ z, φ (z + u i)) = ∑ z, φ z := Equiv.sum_comp (Equiv.addRight (u i)) φ
  simp_rw [hh]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_pos.ne'

theorem torus_mean (φ : Torus n s → ℝ) : mean φ = average s n φ := by
  have ha := mesh_pos n
  unfold PeriodicMass.average mean
  rw [← volume_eq]
  have hcard : 0 < (Fintype.card (Torus n s) : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem spatial_eq (p : Parameters) (m : ℝ) (n s : ℕ) :
    spatialSecond p m n s = ∫ φ, (mean φ)^2 ∂(torus p s n m).toMeasure := by
  rw [spatialSecond, chi_eq, mul_div_cancel_left₀ _ (by unfold side; positivity)]
  simp_rw [torus_mean]

omit [Nonempty I] in
theorem local_integrable (p : Parameters) (m : ℝ) (u : I → Torus n s) (d : ℕ) :
    Integrable (fun φ => mean (fun i => φ (u i)) ^ d) (torus p s n m).toMeasure :=
  power_integrable _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) u d

/-- Translation averaging and Jensen's inequality. The sample can be
any nonempty list of sites in the inner cube, with repetitions allowed. -/
theorem spatial_le (p : Parameters) (m : ℝ) (u : I → Torus n s) :
    spatialSecond p m n s ≤
      ∫ φ, mean (fun i => φ (u i))^2 ∂(torus p s n m).toMeasure := by
  let ν := (torus p s n m).toMeasure
  let Y (φ : Torus n s → ℝ) (z : Torus n s) := mean (fun i => φ (z + u i))
  have hi (z : Torus n s) (_ : z ∈ Finset.univ) :
      Integrable (fun φ => Y φ z ^ 2) ν :=
    local_integrable p m (fun i => z + u i) _
  have hm : Integrable (fun φ => mean (fun z => Y φ z ^ 2)) ν :=
    (integrable_finsetSum _ hi).div_const _
  have hb (φ : Torus n s → ℝ) : (mean φ)^2 ≤ mean (fun z => Y φ z ^ 2) := by
    conv_lhs => rw [← translated_mean u φ]
    exact mean_sq (Y φ)
  rw [spatial_eq]
  refine (integral_mono (local_integrable p m (fun x : Torus n s => x) 2) hm hb).trans_eq ?_
  have eq (z) : (∫ φ, Y φ z ^ 2 ∂ν) = ∫ φ, mean (fun i => φ (u i))^2 ∂ν :=
    translation p s n m z (fun φ => mean (fun i => φ (u i))^2)
  change (∫ φ, (∑ z, Y φ z ^ 2) / Fintype.card (Torus n s) ∂ν) = _
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_pos.ne'

end Critical

end QuarticField
end
