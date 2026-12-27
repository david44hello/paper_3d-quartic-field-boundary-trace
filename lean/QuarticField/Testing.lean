-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Skeleton

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Finset Barrier
variable {I : Type} [Fintype I]

theorem summation_by_parts (v : I → ℝ) {J : I → I → ℝ} (sym : ∀ i j, J i j = J j i)
    (f g : I → ℝ) :
    ∑ i, g i * applyOp v J f i = ∑ i, f i * applyOp v J g i := by
  have cross : ∑ i, ∑ j, g i * (J i j * f j) = ∑ i, ∑ j, f i * (J i j * g j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sym j i]; ring
  unfold applyOp
  simp only [mul_add, mul_sum, mul_sub, sum_sub_distrib, sum_add_distrib]
  rw [cross]
  congr 2
  · funext i; ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Test the skeleton against any nonnegative function. The source term is
exactly the test evaluated at the source, with coefficient one. -/
theorem test_skeleton [DecidableEq I] {v m q f g : I → ℝ} {J : I → I → ℝ} {s : I}
    {k D : ℝ} (sym : ∀ i j, J i j = J j i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, applyOp v J f i + k*m i * f i ≤ if i = s then 1 else 0)
    (ht : ∀ i, -(D * q i) ≤ applyOp v J g i) :
    k * ∑ i, m i * f i * g i ≤ g s + D * ∑ i, q i * f i := by
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hg i)
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true] at a
  rw [summation_by_parts v sym f g] at a
  have b : -(D * ∑ i, q i * f i) ≤ ∑ i, f i * applyOp v J g i := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ht i) (hf i))
    ring
  have c : k * ∑ i, m i * f i * g i = ∑ i, g i * (k*m i * f i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  linarith only [a, b, c]

/-- Weighted estimate obtained by summing the columns of the pinned
skeleton. Includes the zero boundary extension in the choice of operator. -/
theorem collar_source [DecidableEq I] {v w : I → ℝ} {H J : I → I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (h : ∀ i j, applyOp v J (fun x => H x j) i ≤ if i = j then 1 else 0)
    (i : I) :
    applyOp v J (fun x => ∑ j, w j * H x j) i ≤ w i := by
  have a := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h i j) (hw j)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true] at a
  refine le_trans (le_of_eq ?_) a
  unfold applyOp
  simp only [mul_add, mul_sum, sum_add_distrib, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring

/-- Absorption retaining the leading coefficient. -/
theorem absorb {k χ B : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hsmall : 2 * B ≤ k) (h : k * χ ≤ 1 + B * χ) :
    χ ≤ 2 / k ∧ χ ≤ 1 / k + 2 * B / k ^ 2 := by
  have hχ : χ ≤ 2 / k := by
    by_cases hn : χ < 0
    · exact hn.le.trans (by positivity)
    rw [le_div_iff₀ hk]
    linarith only [h, mul_le_mul_of_nonneg_right hsmall (not_lt.mp hn)]
  refine ⟨hχ, ?_⟩
  apply le_of_mul_le_mul_left _ hk
  calc
    _ ≤ 1 + B * χ := h
    _ ≤ 1 + B * (2/k) := by gcongr
    _ = _ := by field_simp

/-- Weighted Simon–Lieb exit argument. q is a³w, m vanishes away from
the surface and E is the crossing-edge matrix. The diagonal term for
surface sites is kept separate from the crossing edges. -/
theorem exit_estimate {f m q : I → ℝ} {H E : I → I → ℝ} {A B : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hq : ∀ i, 0 ≤ q i) (hH : ∀ i j, 0 ≤ H i j)
    (hE : ∀ u t, 0 ≤ E u t)
    (hpin : ∀ i, m i ≠ 0 → q i ≤ A * m i)
    (hout : ∀ i, m i = 0 → f i ≤ ∑ t, ∑ u, H i u * E u t * f t)
    (hflux : ∀ t, (∑ u, (∑ i, q i * H i u) * E u t) ≤ B * m t) :
    (∑ i, q i * f i) ≤ (A+B) * ∑ i, m i * f i := by
  have haux (i : I) : q i * f i ≤ A * (m i * f i) +
      ∑ t, ∑ u, q i * H i u * E u t * f t := by
    by_cases hi : m i = 0
    · simpa only [hi, zero_mul, mul_zero, zero_add, mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (hout i hi) (hq i)
    · rw [← mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hpin i hi) (hf i))
        (sum_nonneg fun t _ => sum_nonneg fun u _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hq i) (hH i u)) (hE u t)) (hf t))
  refine (sum_le_sum fun i _ => haux i).trans ?_
  rw [sum_add_distrib, add_mul, mul_sum, sum_comm (f := fun i t =>
    ∑ u, q i * H i u * E u t * f t)]
  refine add_le_add le_rfl ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [sum_comm, ← mul_assoc]
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hflux t) (hf t)

/-- Each crossing edge costs O(a²) by the linear collar estimate.
The degree condition is on the *sum* of the crossing couplings. -/
theorem exit_flux {q m : I → ℝ} {H E : I → I → ℝ} {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hE : ∀ u t, 0 ≤ E u t)
    (hm : ∀ t, m t ≠ 0 → c * a^2 ≤ m t)
    (hs : ∀ t, m t = 0 → ∀ u, E u t = 0)
    (hd : ∀ t, ∑ u, E u t ≤ 6*a)
    (hu : ∀ u t, E u t ≠ 0 → (∑ i, q i * H i u) ≤ C*a) (t : I) :
    (∑ u, (∑ i, q i * H i u) * E u t) ≤ (6*C/c) * m t := by
  by_cases h : m t = 0
  · simp [hs t h, h]
  calc
    _ ≤ ∑ u, C*a * E u t := by
      refine sum_le_sum fun u _ => ?_
      by_cases he : E u t = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (hu u t he) (hE u t)
    _ ≤ C*a * (6*a) := by rw [← mul_sum]; gcongr; exact hd t
    _ = (6*C/c) * (c * a^2) := by field_simp
    _ ≤ _ := by gcongr; exact hm t h

end Surface

end QuarticField
end
