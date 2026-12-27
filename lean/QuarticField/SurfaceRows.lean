-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Potential
public import QuarticField.Penalty

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Finset Barrier

variable {I : Type} [Fintype I]

/-- Absorb the weighted surface defect after testing with one.
The normalization used here is that of the weighted Hessian estimate. -/
theorem row_bound [DecidableEq I] {v m q f : I → ℝ} {J : I → I → ℝ} {s : I}
    {k C E : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (he : 0 ≤ E)
    (small : 2 * (C*E) ≤ Real.sqrt k)
    (sym : ∀ i j, J i j = J j i) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, applyOp v J f i + k*m i * f i ≤ if i = s then 1 else 0)
    (hv : ∀ i, -(C * Real.sqrt k * q i) ≤ v i)
    (hx : (∑ i, q i * f i) ≤ E * ∑ i, m i * f i) :
    (∑ i, m i * f i) ≤ 2/k ∧
    (∑ i, m i * f i) ≤ 1/k + 2*(C*E)*Real.sqrt k/k^2 := by
  have ht (i : I) : -(C * Real.sqrt k * q i) ≤ applyOp v J (fun _ => 1) i := by
    simpa [applyOp] using hv i
  have a := test_skeleton sym hf (fun _ => zero_le_one) h ht
  simp only [mul_one] at a
  have b := a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [← mul_assoc, mul_right_comm C] at b
  have hs : 2*(C*E*Real.sqrt k) ≤ k := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg k)).trans_eq (Real.mul_self_sqrt hk.le)
  rw [mul_assoc 2 (C * E)]
  exact absorb hk (by positivity) hs b

/-- The distance test has no source term. The two losses are the
bounded difference operator on the test and the negative potential. -/
theorem distance_bound [DecidableEq I] {v m q f g d : I → ℝ} {J : I → I → ℝ} {s : I}
    {k C E A M : ℝ} (hk : 1 ≤ k) (hc : 0 ≤ C) (he : 0 ≤ E)
    (ha : 0 ≤ A) (hM : 0 ≤ M)
    (sym : ∀ i j, J i j = J j i) (hf : ∀ i, 0 ≤ f i)
    (hm : ∀ i, 0 ≤ m i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, applyOp v J f i + k*m i * f i ≤ if i = s then 1 else 0)
    (hv : ∀ i, -(C * k ^ (1/3 : ℝ) * q i) ≤ v i)
    (hx : (∑ i, q i * f i) ≤ E * ∑ i, m i * f i)
    (hr : (∑ i, m i * f i) ≤ 2/k)
    (hg : ∀ i, d i ^ 2 ≤ g i) (hb : ∀ i, g i ≤ M) (hs : g s = 0)
    (hd : ∀ i, -(A * q i) ≤ ∑ j, J i j * (g i - g j)) :
    k * ∑ i, m i * f i * d i ^ 2 ≤ 2 * (C*M + A) * E * k ^ (-(2/3 : ℝ)) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let u := k ^ (1/3 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hk (by norm_num)
  have hu0 := zero_le_one.trans hu
  have hg0 (i : I) := (sq_nonneg _).trans (hg i)
  have ht (i : I) : -((C*M+A)*u*q i) ≤ applyOp v J g i := by
    have p := mul_le_mul_of_nonneg_right (hv i) (hg0 i)
    have t := mul_le_mul_of_nonneg_left (hb i) (show 0 ≤ C*u*q i from
      mul_nonneg (mul_nonneg hc hu0) (hq i))
    have r := mul_le_mul_of_nonneg_left hu (mul_nonneg ha (hq i))
    unfold applyOp
    unfold u at *
    linarith only [p, t, r, hd i]
  have a := test_skeleton sym hf hg0 h ht
  rw [hs, zero_add] at a
  calc
    _ ≤ k * ∑ i, m i * f i * g i := mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (mul_nonneg (hm i) (hf i))) hk0.le
    _ ≤ _ := a
    _ ≤ (C*M + A)*u * (E * (2/k)) :=
      mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hr he)) (by positivity)
    _ = _ := by
      rw [show -(2/3 : ℝ) = 1/3 - 1 by norm_num, Real.rpow_sub_one hk0.ne']
      unfold u
      ring

end Surface

end QuarticField
end
