-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine
public import QuarticField.CutLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Heat
open Real

/-- Extend by zero before changing from the angle to physical momentum. -/
private def scaled (n : ℕ) (t : ℝ) (i : ℤ) (p : ℝ) : ℝ :=
  (Icc (-π) π).indicator (fun θ =>
    cos (θ * i) * exp (-(t * (4 / mesh n ^ 2 * sin (θ/2)^2)))) (mesh n * p)

private theorem rescale (n : ℕ) (t : ℝ) (i : ℤ) :
    line n t i = (2 * π)⁻¹ * ∫ p : ℝ, scaled n t i p := by
  unfold scaled line
  rw [Measure.integral_comp_mul_left, integral_indicator measurableSet_Icc,
    abs_of_pos (inv_pos.mpr (mesh_pos n)), smul_eq_mul, mul_inv, mul_assoc]

private theorem scaled_measurable (n : ℕ) (t : ℝ) (i : ℤ) :
    Measurable (scaled n t i) := by
  have hm : Measurable (fun θ : ℝ =>
      cos (θ * i) * exp (-(t * (4 / mesh n ^ 2 * sin (θ/2)^2)))) := by fun_prop
  exact (hm.indicator measurableSet_Icc).comp (measurable_const.mul measurable_id)

private theorem cos_exp_bound (u v : ℝ) : ‖cos u * exp v‖ ≤ exp v := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos v)]
  exact mul_le_of_le_one_left (exp_pos v).le (abs_cos_le_one u)

/-- The sine lower bound on the original angle interval gives an
integrable Gaussian independent of both mesh and site. -/
private theorem scaled_bound {t : ℝ} (ht : 0 < t) (n : ℕ) (i : ℤ) (p : ℝ) :
    ‖scaled n t i p‖ ≤ exp (-(t * (4 / π^2)) * p^2) := by
  unfold scaled
  by_cases hp : mesh n * p ∈ Icc (-π) π
  · rw [indicator_of_mem hp]
    have ha := mesh_pos n
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (Free.sin_lower (abs_le.mpr hp)) 2
    simp only [sq_abs, mul_pow] at hsq
    have hle : 4 / π^2 * p^2 ≤ 4 / mesh n ^ 2 * sin (mesh n * p / 2)^2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hsq]
    refine (cos_exp_bound _ _).trans (exp_le_exp.mpr ?_)
    rw [neg_mul, mul_assoc t]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hle ht.le)
  · rw [indicator_of_notMem hp, norm_zero]
    exact (exp_pos _).le

private theorem symbol_sinc (n : ℕ) (p : ℝ) :
    4 / mesh n ^ 2 * sin (mesh n * p / 2)^2 =
      p^2 * sinc (mesh n * p / 2)^2 := by
  have hs (u : ℝ) : sin u = u * sinc u := by
    by_cases hu : u = 0
    · simp [hu]
    rw [sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]
  rw [hs]
  have ha := (mesh_pos n).ne'
  field_simp
  ring

private theorem scaled_limit (t : ℝ) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {i : ℕ → ℤ} {x : ℝ} (hi : Tendsto (fun j => mesh (σ j) * i j) atTop (𝓝 x))
    (p : ℝ) :
    Tendsto (fun j => scaled (σ j) t (i j) p) atTop (𝓝 (cos (p*x) * exp (-(t * p^2)))) := by
  have ha : Tendsto (fun j => mesh (σ j) * p) atTop (𝓝 0) := by
    simpa using (Cut.mesh_small.comp hσ).mul_const p
  have hs : Tendsto (fun j => sinc (mesh (σ j) * p / 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto _).comp (ha.div_const 2)
  have hd : Tendsto (fun j => p^2 * sinc (mesh (σ j) * p / 2)^2) atTop (𝓝 (p^2)) := by
    simpa using (hs.pow 2).const_mul (p^2)
  have hc := (continuous_cos.tendsto _).comp (hi.const_mul p)
  have he := (continuous_exp.tendsto _).comp (hd.const_mul t).neg
  refine (hc.mul he).congr' ?_
  filter_upwards [ha.eventually (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with j hj
  change mesh (σ j) * p ∈ Icc (-π) π at hj
  simp only [Function.comp_apply, scaled, indicator_of_mem hj, symbol_sinc,
    mul_left_comm p, mul_assoc]

/-- Diffusive scaling of the one-dimensional lattice heat kernel, along
any sequence of refining meshes and convergent physical displacements. -/
theorem line_limit {t : ℝ} (ht : 0 < t) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {i : ℕ → ℤ} {x : ℝ} (hi : Tendsto (fun j => mesh (σ j) * i j) atTop (𝓝 x)) :
    Tendsto (fun j => line (σ j) t (i j)) atTop (𝓝 (continuousLine t x)) := by
  simp_rw [rescale, continuousLine]
  apply Tendsto.const_mul
  exact tendsto_integral_of_dominated_convergence
    (fun p : ℝ => exp (-(t * (4 / π^2)) * p^2))
    (fun j => (scaled_measurable (σ j) t (i j)).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq (by positivity))
    (fun j => ae_of_all _ (scaled_bound ht (σ j) (i j)))
    (ae_of_all _ (scaled_limit t hσ hi))

/-- Continuity in displacement at every positive time. -/
theorem continuousLine_continuous {t : ℝ} (ht : 0 < t) : Continuous (continuousLine t) := by
  unfold continuousLine
  refine continuous_const.mul (continuous_of_dominated
    (F := fun x p : ℝ => cos (p*x) * exp (-(t * p^2)))
    (bound := fun p => exp (-t * p^2)) ?_ ?_ (integrable_exp_neg_mul_sq ht) ?_)
  · intro x
    exact (show Continuous (fun p : ℝ => cos (p*x) * exp (-(t * p^2))) by
      fun_prop).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun p => by
      rw [neg_mul]
      exact cos_exp_bound _ _
  · exact ae_of_all _ fun p => by fun_prop

end QuarticField.Heat
end
