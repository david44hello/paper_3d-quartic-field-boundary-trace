-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Green

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Free
open Real

def factor (k : ℤ) (x : ℝ) : ℂ := Complex.exp (((k : ℂ)*Complex.I) * x)

theorem integral_factor {k : ℤ} (hk : k ≠ 0) :
    (∫ x in Icc (-π) π, factor k x) = 0 := by
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  unfold factor
  rw [integral_exp_mul_complex hc]
  have eq : Complex.exp ((k : ℂ)*Complex.I * (π:ℂ)) =
      Complex.exp ((k : ℂ)*Complex.I * ((-π : ℝ) : ℂ)) := by
    rw [show (k : ℂ)*Complex.I * (π:ℂ) =
      (k : ℂ) * (2*(π:ℂ)*Complex.I) + (k : ℂ)*Complex.I * ((-π : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [eq, sub_self, zero_div]

theorem factor_prod (x : Site) (θ : Space) :
    (∏ i, factor (x i) (θ i)) = Complex.exp ((wave x θ : ℂ) * Complex.I) := by
  unfold factor wave
  rw [← Complex.exp_sum]
  push_cast
  rw [Finset.sum_mul]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ => by ring)

theorem integral_prod_zero {x : Site} (hx : x ≠ 0) :
    (∫ θ : Space in zone, ∏ i, factor (x i) (θ i)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let ρ := (volume : Measure ℝ).restrict (Icc (-π) π)
  have e : (volume : Measure Space).restrict zone = Measure.pi (fun _ : Fin 3 => ρ) := by
    have h := Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ => Icc (-π) π)
    rw [Set.pi_univ_Icc (fun _ : Fin 3 => -π) (fun _ => π)] at h
    exact h
  rw [e, integral_fintype_prod_eq_prod (fun i => factor (x i))]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (integral_factor hj)

theorem integral_wave_zero {x : Site} (hx : x ≠ 0) :
    (∫ θ in zone, cos (wave x θ)) = 0 := by
  have hi : IntegrableOn (fun θ => ∏ i, factor (x i) (θ i)) zone := by
    refine ContinuousOn.integrableOn_compact zone_compact ?_
    apply Continuous.continuousOn
    unfold factor
    fun_prop
  have h := integral_re hi
  rw [integral_prod_zero hx] at h
  change (∫ θ in zone, (∏ i, factor (x i) (θ i)).re) = (0:ℂ).re at h
  simpa [factor_prod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h

theorem wave_add (x y : Site) (θ : Space) :
    wave (x + y) θ = wave x θ + wave y θ := by
  simp [wave, mul_add, Finset.sum_add_distrib]

theorem wave_shift (x : Site) (i : Fin 3) (k : ℤ) (θ : Space) :
    wave (shift x i k) θ = wave x θ + θ i * k := by
  rw [shift, wave_add]
  congr 1
  simp [wave, Pi.single_apply, mul_ite]

theorem neighboring_modes (n : ℕ) (x : Site) (θ : Space) (i : Fin 3) :
    mode n (shift x i 1) θ + mode n (shift x i (-1)) θ =
      (2 - 4 * sin (θ i / 2)^2) * mode n x θ := by
  simp only [mode, wave_shift, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
    ← sub_eq_add_neg, cos_add, cos_sub]
  have h : cos (θ i) = 1 - 2*sin (θ i / 2)^2 := by
    have hh := cos_two_mul' (θ i / 2)
    rw [two_mul, add_halves] at hh
    linarith [sin_sq_add_cos_sq (θ i / 2)]
  rw [h]
  ring

theorem mode_equation (n : ℕ) (x : Site) (θ : Space) :
    (mesh n ^ 2 + 6) * mode n x θ =
      mesh n ^ 2 * cos (wave x θ) +
        ∑ i, (mode n (shift x i 1) θ + mode n (shift x i (-1)) θ) := by
  simp_rw [neighboring_modes]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h : symbol n θ * mode n x θ = cos (wave x θ) :=
    mul_div_cancel₀ _ (symbol_pos n θ).ne'
  rw [← h]
  unfold symbol
  have ha := mesh_pos n
  push_cast
  field_simp
  ring

theorem wave_integral (x : Site) :
    (∫ θ in zone, cos (wave x θ)) = if x = 0 then (2 * π)^3 else 0 := by
  split_ifs with h
  · subst x
    have hv : volume.real zone = (2 * π)^3 := by
      unfold Measure.real zone
      rw [Real.volume_Icc_pi_toReal (fun _ => by linarith [Real.pi_pos])]
      simp [two_mul]
    simp [wave, hv]
  exact integral_wave_zero h

/-- Counting-form resolvent identity with a³ as the reference volume.
At the source, multiplication by the squared mesh leaves 1/a. -/
theorem equation (n : ℕ) (x : Site) :
    (mesh n ^ 2 + 6) * green n x =
      (if x = 0 then (mesh n)⁻¹ else 0) +
        ∑ i, (green n (shift x i 1) + green n (shift x i (-1))) := by
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun θ => mode n (shift x i 1) θ + mode n (shift x i (-1)) θ) zone :=
    (mode_integrable _ _).add (mode_integrable _ _)
  have hc : IntegrableOn (fun θ => cos (wave x θ)) zone := by
    refine ContinuousOn.integrableOn_compact zone_compact (Continuous.continuousOn ?_)
    unfold wave; fun_prop
  have he := congrArg (fun f : Space → ℝ => ∫ θ in zone, f θ)
    (funext (mode_equation n x))
  rw [integral_const_mul, integral_add (hc.const_mul _) (integrable_finsetSum _ hi),
    integral_const_mul, wave_integral, integral_finsetSum _ hi] at he
  simp_rw [integral_add (mode_integrable n _) (mode_integrable n _)] at he
  have hs : scale n * (mesh n ^ 2 * (if x = 0 then (2*π)^3 else 0)) =
      if x = 0 then (mesh n)⁻¹ else 0 := by
    have h := mesh_pos n
    unfold scale
    split_ifs
    · field_simp
    simp
  simp_rw [integral_form, ← mul_add]
  rw [mul_left_comm, he, mul_add, hs, Finset.mul_sum]

end Free

end QuarticField
end
