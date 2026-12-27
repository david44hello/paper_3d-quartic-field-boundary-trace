-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Heat
open Real Free

private def damp (n : ℕ) (t x : ℝ) :=
  exp (-(t * (4 / mesh n ^ 2 * sin (x / 2) ^ 2)))

private def dampedWave (n : ℕ) (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  factor k x * (damp n t x : ℂ)

private theorem dampedWave_parts (n : ℕ) (t : ℝ) (k : ℤ) (x : ℝ) :
    (dampedWave n t k x).re = cos (x * k) * damp n t x ∧
    (dampedWave n t k x).im = sin (x * k) * damp n t x := by
  have h : (k : ℂ) * Complex.I * x = ((x * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold dampedWave factor
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem odd_integral {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    (∫ x in Icc (-π) π, f x) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
  simp only [hf, neg_neg, intervalIntegral.integral_neg] at h
  linarith

/-- Reflection cancels the imaginary part, leaving the cosine transform. -/
private theorem dampedWave_integral (n : ℕ) (t : ℝ) (k : ℤ) :
    (∫ x in Icc (-π) π, dampedWave n t k x) =
      ((∫ x in Icc (-π) π, cos (x * k) * damp n t x : ℝ) : ℂ) := by
  have hi : IntegrableOn (dampedWave n t k) (Icc (-π) π) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    unfold dampedWave factor damp
    fun_prop
  apply Complex.ext
  · rw [Complex.ofReal_re]
    refine (integral_re hi).symm.trans (integral_congr_ae (ae_of_all _ fun x =>
      (dampedWave_parts n t k x).1))
  · rw [Complex.ofReal_im]
    refine (integral_im hi).symm.trans ?_
    change (∫ x in Icc (-π) π, (dampedWave n t k x).im) = 0
    apply odd_integral
    intro x
    rw [(dampedWave_parts _ _ _ _).2, (dampedWave_parts _ _ _ _).2]
    simp [damp, neg_div]

private def timeMode (n : ℕ) (z : Site) (θ : Space) (t : ℝ) :=
  cos (wave z θ) * exp (-symbol n θ * t)

private theorem timeMode_product (n : ℕ) (z : Site) (θ : Space) (t : ℝ) :
    timeMode n z θ t = exp (-t) * (∏ i, dampedWave n t (z i) (θ i)).re := by
  have hd : (∏ i, damp n t (θ i)) = exp (-(t * (4 / mesh n ^ 2 *
      ∑ i, sin (θ i / 2) ^ 2))) := by
    unfold damp
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hw : (Complex.exp ((wave z θ : ℂ) * Complex.I)).re = cos (wave z θ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  unfold timeMode dampedWave
  rw [Finset.prod_mul_distrib, factor_prod, ← Complex.ofReal_prod, hd, Complex.re_mul_ofReal, hw]
  rw [show -symbol n θ * t = -t + -(t * (4 / mesh n ^ 2 * ∑ i, sin (θ i / 2) ^ 2))
    by unfold symbol; ring, Real.exp_add]
  ring

private theorem product_integral (n : ℕ) (z : Site) (t : ℝ) :
    (∫ θ : Space in zone, (∏ i, dampedWave n t (z i) (θ i)).re) =
      ∏ i, ∫ x in Icc (-π) π, cos (x * z i) * damp n t x := by
  have hi : IntegrableOn (fun θ : Space => ∏ i, dampedWave n t (z i) (θ i)) zone := by
    refine ContinuousOn.integrableOn_compact zone_compact (Continuous.continuousOn ?_)
    unfold dampedWave factor damp
    fun_prop
  let ρ := (volume : Measure ℝ).restrict (Icc (-π) π)
  have he : (volume : Measure Space).restrict zone = Measure.pi (fun _ : Fin 3 => ρ) := by
    have h := Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ => Icc (-π) π)
    rw [Set.pi_univ_Icc (fun _ : Fin 3 => -π) (fun _ => π)] at h
    exact h
  refine (integral_re hi).trans ?_
  change (∫ θ : Space in zone, ∏ i, dampedWave n t (z i) (θ i)).re = _
  rw [he, integral_fintype_prod_eq_prod (fun i => dampedWave n t (z i))]
  unfold ρ
  simp_rw [dampedWave_integral]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

private theorem timeMode_integral (n : ℕ) (z : Site) (t : ℝ) :
    scale n * (∫ θ in zone, timeMode n z θ t) = exp (-t) * kernel n t z := by
  simp_rw [timeMode_product]
  rw [integral_const_mul, product_integral]
  unfold kernel line scale damp
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The mass term bounds the absolute integrand by exp (-t) uniformly
over the finite Fourier zone. -/
private theorem timeMode_integrable (n : ℕ) (z : Site) :
    Integrable (Function.uncurry (timeMode n z))
      ((volume.restrict zone).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have : IsFiniteMeasure ((volume : Measure Space).restrict zone) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact zone_compact.measure_lt_top⟩
  have ht : Integrable (fun t : ℝ => exp (-t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  have hc : Continuous (Function.uncurry (timeMode n z)) := by
    unfold Function.uncurry timeMode wave symbol
    fun_prop
  refine (ht.comp_snd (volume.restrict zone)).mono' hc.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (zone_measurable.prod measurableSet_Ioi)] with u hu
  have ht' : 0 < u.2 := hu.2
  change ‖cos (wave z u.1) * exp (-symbol n u.1 * u.2)‖ ≤ exp (-u.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff]
  exact le_mul_of_one_le_left ht'.le (symbol_ge _ _)

private theorem timeMode_laplace (n : ℕ) (z : Site) (θ : Space) :
    (∫ t in Ioi (0 : ℝ), timeMode n z θ t) = mode n z θ := by
  unfold timeMode mode
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (symbol_pos n θ))]
  simp [div_eq_mul_inv]

/-- Absolute time integrability at every lattice site, including the origin. -/
theorem kernel_integrable (n : ℕ) (z : Site) :
    IntegrableOn (fun t => exp (-t) * kernel n t z) (Ioi (0 : ℝ)) := by
  simp_rw [← timeMode_integral]
  exact (timeMode_integrable n z).integral_prod_right.const_mul (scale n)

/-- Laplace representation of the massive lattice Green function. -/
theorem green_integral (n : ℕ) (z : Site) :
    green n z = ∫ t in Ioi (0 : ℝ), exp (-t) * kernel n t z := by
  rw [integral_form]
  simp_rw [← timeMode_laplace n z]
  rw [integral_integral_swap (timeMode_integrable n z), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (timeMode_integral n z))

end QuarticField.Heat
end
