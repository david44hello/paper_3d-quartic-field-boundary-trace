-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Real

variable {X : Type} [MeasurableSpace X] {P Q : Measure X}
  [IsProbabilityMeasure P]

/-- Jensen's step with a density-ratio cost. The observable is already
centered at the comparison law, so its mean under P is the mean shift. -/
theorem change_of_measure {f : X → ℝ} {K t B : ℝ} (hi : Integrable f P) (hj : Integrable (fun x => exp (t*f x)) P)
    (hd : P ≤ ENNReal.ofReal (exp K) • Q)
    (hq : Integrable (fun x => exp (t*f x)) Q)
    (hc : (∫ x, exp (t*f x) ∂Q) ≤ exp B) :
    t * (∫ x, f x ∂P) ≤ K + B := by
  let m := t * (∫ x, f x ∂P)
  have hm (x) : exp m * (t*f x - m + 1) ≤ exp (t*f x) :=
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
      (by rw [← exp_add, add_sub_cancel])
  have ha : Integrable (fun x => t*f x - m) P :=
    (hi.const_mul t).sub (integrable_const _)
  have hu : Integrable (fun x => exp m * (t*f x - m + 1)) P :=
    (ha.add (integrable_const 1)).const_mul _
  have hl : exp m ≤ ∫ x, exp (t*f x) ∂P := by
    have h := integral_mono hu hj hm
    rw [integral_const_mul, integral_add ha (integrable_const _),
      integral_sub (hi.const_mul t) (integrable_const _),integral_const_mul] at h
    simpa [m] using h
  have he : (∫ x, exp (t*f x) ∂P) ≤ exp K * (∫ x, exp (t*f x) ∂Q) := by
    have hn (x) := (exp_pos (t*f x)).le
    have hle := lintegral_mono' (f := fun x => ENNReal.ofReal (exp (t*f x))) hd le_rfl
    rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn),
      ← ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ hn), ← ENNReal.ofReal_mul (exp_pos K).le] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le (integral_nonneg hn))).mp hle
  exact exp_le_exp.mp (hl.trans (he.trans ((mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans_eq
    (exp_add K B).symm)))

theorem entropy_gap {R C D a N u v t : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hn : 0 < N)
    (hv : R^3 ≤ a^3*N) (ht : t = (√R)⁻¹)
    (hp : t*u ≤ C*R^2 + log 2 + D*t^2*R^3)
    (hm : (-t)*v ≤ C*R^2 + log 2 + D*(-t)^2*R^3) :
    (u-v)/(a^3*N) ≤ 2*(C+1+D)/√R := by
  have hr := zero_lt_one.trans_le hR
  have ht2 : t^2*R^3 = R^2 := by
    rw [ht,inv_pow,sq_sqrt hr.le]; field_simp
  rw [neg_sq] at hm
  have hlog : log 2 ≤ R^2 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), one_le_pow₀ hR (n := 2)]
  have hb : t*(u-v) ≤ 2*(C+1+D)*R^2 := by
    rw [mul_assoc D, ht2] at hp hm
    linarith
  have hz := mul_le_mul_of_nonneg_left hb (sqrt_pos.mpr hr).le
  rw [ht, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr hr).ne', one_mul] at hz
  apply (div_le_iff₀ (by positivity : 0 < a^3*N)).mpr
  refine hz.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (by positivity)))
  have he := sqrt_pos.mpr hr
  field_simp
  nlinarith [sq_sqrt hr.le]

/-- If every translated comparison bounds the same pointwise gap,
the mean bound applies to that gap itself. -/
theorem pointwise {I : Type} [Fintype I] [Nonempty I]
    {d : I → ℝ} {A B : ℝ} (h : ∀ i, A ≤ d i)
    (hm : (∑ i, d i) / (Fintype.card I:ℝ) ≤ B) : A ≤ B := by
  refine le_trans ?_ hm
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm A] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

/-- Apply the surface cost and the volume estimate in the two opposite
directions. The centering constant is the same in both inequalities. -/
theorem averaged {P' : Measure X} [IsProbabilityMeasure P']
    {R C D a N : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (hn : 0 < N) (hv : R^3 ≤ a^3*N)
    (f : X → ℝ) (m : ℝ) (hi : Integrable f P) (hj : Integrable f P')
    (hP : P ≤ ENNReal.ofReal (2 * exp (C*R^2)) • Q)
    (hQ : P' ≤ ENNReal.ofReal (2 * exp (C*R^2)) • Q)
    (hpos : Integrable (fun x => exp ((√R)⁻¹*(f x-m))) P)
    (hneg : Integrable (fun x => exp (-(√R)⁻¹*(f x-m))) P')
    (hc : ∀ t, |t| ≤ (√R)⁻¹ → Integrable (fun x => exp (t*(f x-m))) Q ∧
      (∫ x, exp (t*(f x-m)) ∂Q) ≤ exp (D*t^2*R^3)) :
    ((∫ x, f x ∂P) - ∫ x, f x ∂P') / (a^3*N) ≤ 2*(C+1+D)/√R := by
  have he : 2 * exp (C*R^2) = exp (C*R^2 + log 2) := by
    rw [exp_add, exp_log (by norm_num),mul_comm]
  rw [he] at hP hQ
  have h1 := hc (√R)⁻¹ (by rw [abs_of_nonneg (by positivity)])
  have h2 := hc (-(√R)⁻¹) (by rw [abs_neg, abs_of_nonneg (by positivity)])
  have hp := change_of_measure (f := fun x => f x - m)
    (hi.sub (integrable_const m)) hpos hP h1.1 h1.2
  have hm := change_of_measure (f := fun x => f x - m)
    (hj.sub (integrable_const m)) hneg hQ h2.1 h2.2
  have ht := entropy_gap hR hC hD ha hn hv rfl hp hm
  rw [integral_sub hi (integrable_const _), integral_sub hj (integrable_const _),
    integral_const, integral_const, probReal_univ, probReal_univ, sub_sub_sub_cancel_right] at ht
  exact ht

end BoundaryCost

end QuarticField
end
