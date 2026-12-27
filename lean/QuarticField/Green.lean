-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Free
open Real

def zone : Set Space := Icc (fun _ => -π) (fun _ => π)
def wave (x : Site) (θ : Space) := ∑ i, θ i * (x i : ℝ)
def symbol (n : ℕ) (θ : Space) := 1 + 4 / mesh n ^ 2 * ∑ i, sin (θ i / 2)^2
def mode (n : ℕ) (x : Site) (θ : Space) := cos (wave x θ) / symbol n θ
def scale (n : ℕ) := (2 * π * mesh n)⁻¹ ^ 3

theorem zone_compact : IsCompact zone := isCompact_Icc
theorem zone_measurable : MeasurableSet zone := measurableSet_Icc
theorem scale_pos (n : ℕ) : 0 < scale n := by
  have := mesh_pos n
  unfold scale
  positivity

theorem symbol_ge (n : ℕ) (θ : Space) : 1 ≤ symbol n θ := by
  unfold symbol
  exact le_add_of_nonneg_right (by positivity)

theorem symbol_pos (n : ℕ) (θ : Space) : 0 < symbol n θ :=
  zero_lt_one.trans_le (symbol_ge n θ)

theorem mode_continuous (n : ℕ) (x : Site) : Continuous (mode n x) := by
  apply Continuous.div
  · unfold wave; fun_prop
  · unfold symbol; fun_prop
  · exact fun θ => (symbol_pos n θ).ne'

theorem mode_integrable (n : ℕ) (x : Site) : IntegrableOn (mode n x) zone :=
  (mode_continuous n x).continuousOn.integrableOn_compact zone_compact

theorem integral_form (n : ℕ) (x : Site) :
    green n x = scale n * ∫ θ in zone, mode n x θ := rfl

theorem sin_lower {u : ℝ} (hu : |u| ≤ π) : |u| ≤ π * |sin (u/2)| := by
  have h := Real.mul_le_sin (show 0 ≤ |u| / 2 by positivity) (by linarith)
  have he : |u| / π ≤ sin (|u| / 2) := by
    rw [show |u| / π = 2 / π * (|u| / 2) by ring]
    exact h
  have ha := (div_le_iff₀' pi_pos).mp he
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
  rcases le_total 0 u with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact le_abs_self _
  · rw [abs_of_nonpos hneg, neg_div, sin_neg]; exact neg_le_abs _

theorem norm_bound {θ : Space} (hθ : θ ∈ zone) :
    ‖θ‖ ^ 2 ≤ π ^ 2 * ∑ i, sin (θ i / 2) ^ 2 := by
  have hnn : 0 ≤ π ^ 2 * ∑ i, sin (θ i / 2) ^ 2 := by positivity
  apply (Real.le_sqrt (norm_nonneg _) hnn).mp
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (Real.le_sqrt (abs_nonneg _) hnn).mpr ?_
  have h := sin_lower (abs_le.mpr ⟨hθ.1 i, hθ.2 i⟩)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [mul_pow, sq_abs] at hsq
  rw [sq_abs]
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => sin (θ j / 2) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _))

def majorant (θ : Space) : ℝ := π^2 * (‖θ‖^2)⁻¹

theorem majorant_integrable : IntegrableOn majorant zone := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hint : IntegrableOn majorant (Metric.ball (0 : Space) (π + 1)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := π^2) (α := (2:ℝ)) (by rw [hdim]; decide)
      (by rw [hdim]; norm_num)
    · refine ae_of_all _ fun x => ?_
      simp only [majorant, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ π^2 * (‖x‖^2)⁻¹), Real.rpow_neg (norm_nonneg _), Real.rpow_two, le_refl]
    · unfold majorant; fun_prop
  apply hint.mono_set
  intro θ hθ
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg pi_pos.le).mpr ?_) (lt_add_one _)
  exact fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hθ.1 i, hθ.2 i⟩

theorem scaled_mode_bound (n : ℕ) {θ : Space} (hθ : θ ∈ zone) (hne : θ ≠ 0) :
    mode n 0 θ ≤ mesh n ^ 2 * majorant θ := by
  have hp := mesh_pos n
  have hnorm := norm_pos_iff.mpr hne
  have hw : wave 0 θ = 0 := by simp [wave]
  rw [mode, hw, Real.cos_zero, majorant, div_le_iff₀ (symbol_pos n θ)]
  unfold symbol
  have h := norm_bound hθ
  have h' : 0 ≤ π^2 * ∑ i, sin (θ i / 2) ^ 2 := by positivity
  field_simp
  nlinarith only [h,h',sq_nonneg (π*mesh n)]

theorem diagonal_uniform (n : ℕ) :
    mesh n * green n 0 ≤ ((2*π)⁻¹)^3 * ∫ θ in zone, majorant θ := by
  have ha := mesh_pos n
  rw [integral_form, ← mul_assoc]
  have h : (∫ θ in zone, mode n 0 θ) ≤ ∫ θ in zone, mesh n^2 * majorant θ := by
    refine integral_mono_ae (mode_integrable n 0) (majorant_integrable.const_mul _) ?_
    filter_upwards [ae_restrict_mem zone_measurable, ae_restrict_of_ae (volume.ae_ne (0:Space))]
      with θ hθ hn
    exact scaled_mode_bound n hθ hn
  refine (mul_le_mul_of_nonneg_left h (mul_pos ha (scale_pos n)).le).trans (le_of_eq ?_)
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  unfold scale
  field_simp

end Free

end QuarticField
end
