-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Heat
open Real

theorem width_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < width n t := by
  unfold width
  positivity

/-- The sum of the three absolute displacements dominates the maximum norm. -/
theorem LineEstimate.kernel_bound (h : LineEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ n z t, 0 < t →
      |kernel n t z| ≤ A / width n t ^ 3 * exp (-(‖point n z‖ / width n t)) := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C^3, by positivity, ?_⟩
  intro n z t ht
  have hw := width_pos n ht
  have hr : ‖point n z‖ ≤ ∑ i, |mesh n * (z i : ℝ)| := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    intro i
    rw [point, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |mesh n * (z j : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [kernel, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc n t ht (z i))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_pow, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hr hw.le))) (by positivity)

private theorem exp_neg_mul_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    exp (-x) * x^m ≤ m.factorial := by
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos x), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp x hx m)

/-- Fifth-power decay for summing translated kernels under the time integral. -/
theorem LineEstimate.fifth (h : LineEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : Site) (t : ℝ), 0 < t →
      |exp (-t) * kernel n t z| * ‖point n z‖^5 ≤ C * (exp (-t) * (t+1)) := by
  obtain ⟨A, hA, hk⟩ := h.kernel_bound
  refine ⟨A * 120, by positivity, ?_⟩
  intro n z t ht
  have hw := width_pos n ht
  have h5 : exp (-(‖point n z‖ / width n t)) * (‖point n z‖ / width n t)^5 ≤ 120 := by
    simpa [Nat.factorial] using
      exp_neg_mul_pow (show 0 ≤ ‖point n z‖ / width n t by positivity) 5
  have ha : mesh n ≤ 1 := by
    unfold mesh
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hw2 : width n t^2 ≤ t + 1 := by
    rw [width, Real.sq_sqrt (by positivity)]
    exact add_le_add le_rfl (pow_le_one₀ (mesh_pos n).le ha)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (-t) * (A / width n t ^ 3 * exp (-(‖point n z‖ / width n t))) * ‖point n z‖^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk n z t ht)
        (exp_pos _).le) (by positivity)
    _ = A * (exp (-t) * width n t^2) *
        (exp (-(‖point n z‖ / width n t)) * (‖point n z‖ / width n t)^5) := by
      field_simp
    _ ≤ A * (exp (-t) * (t+1)) * 120 := by gcongr
    _ = _ := by ring

/-- Joint time dependence passes through the bounded Fourier integral. -/
theorem measurable_line (n : ℕ) (i : ℤ) : Measurable (fun t => line n t i) := by
  unfold line
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

theorem measurable_kernel (n : ℕ) (z : Site) : Measurable (fun t => kernel n t z) :=
  Finset.measurable_prod (f := fun i t => line n t (z i)) Finset.univ
    fun i _ => measurable_line n (z i)

/-- Shifting r/u by one absorbs the mesh in the short-time cutoff, since
a ≤ u. This includes the central site r = 0. -/
private theorem near_bound {r a u A : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hau : a ≤ u)
    (hA : 0 < A) :
    A / u^3 * exp (-(r/u)) ≤ A * (exp 1 * 6) / (r+a)^3 := by
  have hu := ha.trans_le hau
  have hratio : (r+a)/u ≤ r/u + 1 := by
    rw [add_div]
    exact add_le_add le_rfl ((div_le_one hu).mpr hau)
  have h3 : exp (-(r/u+1)) * (r/u+1)^3 ≤ 6 := by
    simpa [Nat.factorial] using exp_neg_mul_pow (show 0 ≤ r/u + 1 by positivity) 3
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = A * (exp (-(r/u)) * ((r+a)/u)^3) := by field_simp
    _ ≤ A * (exp (-(r/u)) * (r/u+1)^3) := by gcongr
    _ = A * (exp 1 * (exp (-(r/u+1)) * (r/u+1)^3)) := by
      rw [← mul_assoc (exp 1), ← Real.exp_add, show (1:ℝ) + -(r/u+1) = -(r/u) by ring]
    _ ≤ _ := by gcongr

private theorem far_bound {t u r A : ℝ} (ht : 0 < t) (hu : √t ≤ u) (hr : 0 ≤ r)
    (hA : 0 < A) :
    A / u^3 * exp (-(r/u)) ≤ A * t ^ (-(3/2) : ℝ) := by
  have hs := Real.sqrt_pos.mpr ht
  have hu' := hs.trans_le hu
  have hpow : t ^ (3/2 : ℝ) = (√t)^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
    norm_num
  rw [Real.rpow_neg ht.le, hpow, ← div_eq_mul_inv]
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ A / u^3)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ r/u)))).trans ?_
  gcongr

private theorem tail_integral {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (R^2), t ^ (-(3/2) : ℝ)) = 2 / R := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ) < -1) (pow_pos hR 2),
    show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg R),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hR.le]
  ring

/-- The constant bound is integrated up to R². The remaining time
integral of the inverse three-halves power is exactly 2/R. -/
private theorem integrate_split {f : ℝ → ℝ} {R A B : ℝ} (hR : 0 < R) (hm : Measurable f)
    (hs : ∀ t, 0 < t → |f t| ≤ B / R^3)
    (hl : ∀ t, 0 < t → |f t| ≤ A * t ^ (-(3/2) : ℝ)) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), |f t|) * R ≤ B + 2*A := by
  have hr := pow_pos hR 2
  have hi : IntegrableOn (fun _ : ℝ => B / R^3) (Ioc 0 (R^2)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hj : IntegrableOn (fun t => A * t ^ (-(3/2) : ℝ)) (Ioi (R^2)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ) < -1) hr) A
  have h₁ : IntegrableOn f (Ioc 0 (R^2)) := by
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hs t ht.1
  have h₂ : IntegrableOn f (Ioi (R^2)) := by
    refine Integrable.mono' hj hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hl t (hr.trans ht)
  have hd : Disjoint (Ioc 0 (R^2)) (Ioi (R^2)) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  refine ⟨integrableOn_union.mpr ⟨h₁, h₂⟩, ?_⟩
  rw [setIntegral_union hd measurableSet_Ioi (Integrable.abs h₁) (Integrable.abs h₂)]
  have he := setIntegral_mono_on (Integrable.abs h₁) hi measurableSet_Ioc
    (fun t ht => hs t ht.1)
  have hf := setIntegral_mono_on (Integrable.abs h₂) hj measurableSet_Ioi
    (fun t ht => hl t (hr.trans ht))
  refine (mul_le_mul_of_nonneg_right (add_le_add he hf) hR.le).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hr.le, smul_eq_mul,
    integral_const_mul, tail_integral hR]
  field_simp

/-- Absolute Green kernel estimate, with the mesh included in the
distance so the same estimate holds at the origin. -/
theorem LineEstimate.integrable_and_bound (h : LineEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z,
      IntegrableOn (fun t => exp (-t) * kernel n t z) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |exp (-t) * kernel n t z|) * (‖point n z‖ + mesh n) ≤ C := by
  obtain ⟨A, hA, hk⟩ := h.kernel_bound
  refine ⟨A * (exp 1 * 6) + 2*A, by positivity, ?_⟩
  intro n z
  have ha := mesh_pos n
  have hb (t) (ht : 0 < t) : |exp (-t) * kernel n t z| ≤
      A / width n t ^ 3 * exp (-(‖point n z‖ / width n t)) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))).trans (hk n z t ht)
  refine integrate_split (by positivity)
    ((measurable_id.neg.exp).mul (measurable_kernel n z)) ?_ ?_
  · intro t ht
    have hau : mesh n ≤ width n t := by
      calc
        mesh n = √(mesh n ^ 2) := (Real.sqrt_sq ha.le).symm
        _ ≤ width n t := Real.sqrt_le_sqrt (le_add_of_nonneg_left ht.le)
    exact (hb t ht).trans (near_bound (norm_nonneg _) ha hau hA)
  · intro t ht
    have hu : √t ≤ width n t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact (hb t ht).trans (far_bound ht hu (norm_nonneg _) hA)

theorem LineEstimate.integrable (h : LineEstimate) (n : ℕ) (z : Site) :
    IntegrableOn (fun t => exp (-t) * kernel n t z) (Ioi 0) := by
  obtain ⟨_, _, hb⟩ := h.integrable_and_bound
  exact (hb n z).1

theorem LineEstimate.integrable_abs (h : LineEstimate) (n : ℕ) (z : Site) :
    IntegrableOn (fun t => |exp (-t) * kernel n t z|) (Ioi 0) :=
  Integrable.abs (h.integrable n z)

theorem LineEstimate.integral_bound (h : LineEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z,
      (∫ t in Ioi (0 : ℝ), |exp (-t) * kernel n t z|) * (‖point n z‖ + mesh n) ≤ C := by
  obtain ⟨C, hC, hb⟩ := h.integrable_and_bound
  exact ⟨C, hC, fun n z => (hb n z).2⟩

end QuarticField.Heat
end
