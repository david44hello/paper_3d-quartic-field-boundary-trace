-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Hessian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Finset

/-- The algebra identity for the squared cutoff, hence in particular for
finite matrices or endomorphisms of the weighted coordinate space. -/
theorem commutator_sq {R : Type*} [Ring R] (W A : R) :
    W ^ 2 * A - A * W ^ 2 = 2 * (W * A - A * W) * W +
      (W * (W * A - A * W) - (W * A - A * W) * W) := by
  noncomm_ring

variable {I : Type*} [Fintype I]

def act (m : I → ℝ) (B : I → I → ℝ) (v : I → ℝ) (i : I) :=
  ∑ j, m j * B i j * v j

def comm (w : I → ℝ) (B : I → I → ℝ) (i j : I) := (w i - w j) * B i j

theorem comm_apply (m w : I → ℝ) (B : I → I → ℝ) (v : I → ℝ) :
    act m (comm w B) v = w * act m B v - act m B (w * v) := by
  ext i
  simp only [act, comm, Pi.sub_apply, Pi.mul_apply, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem twice_apply (m w : I → ℝ) (B : I → I → ℝ) (v : I → ℝ) :
    act m (comm (w * w) B) v =
      2 * act m (comm w B) (w * v) + act m (comm w (comm w B)) v := by
  ext i
  simp only [act, comm, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- A weighted Schur estimate. A symmetric nonnegative majorant suffices,
including when the kernel itself is antisymmetric. -/
theorem schur {m : I → ℝ} {B H : I → I → ℝ} {R : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hR : 0 ≤ R) (hH : ∀ i j, H i j = H j i)
    (h : ∀ i j, |B i j| ≤ H i j) (hr : ∀ i, row m H i ≤ R) (v : I → ℝ) :
    square m (act m B v) ≤ R ^ 2 * square m v := by
  have nn : ∀ i j, 0 ≤ m j * H i j := fun i j =>
    mul_nonneg (hm j) ((abs_nonneg _).trans (h i j))
  have aux (i : I) :
      act m B v i ^ 2 ≤ R * ∑ j, m j * H i j * v j ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr i)
      (sum_nonneg fun j _ => mul_nonneg (nn i j) (sq_nonneg _)))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun j _ => nn i j) (fun j _ => mul_nonneg (nn i j) (sq_nonneg (v j))) ?_
    intro j _
    have z : B i j ^ 2 ≤ H i j ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    have a := mul_le_mul_of_nonneg_left z (mul_nonneg (sq_nonneg (m j)) (sq_nonneg (v j)))
    linarith only [a]
  calc
    _ ≤ ∑ i, m i * (R * ∑ j, m j * H i j * v j ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (aux i) (hm i)
    _ = R * diagonalSum m H v := by
      unfold diagonalSum row
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hH j i]; ring
    _ ≤ R * (square m v * R) := mul_le_mul_of_nonneg_left (diagonal_bound hm hr v) hR
    _ = _ := by ring

def first (w : I → ℝ) (B : I → I → ℝ) (i j : I) := |w i - w j| * B i j

def second (w : I → ℝ) (B : I → I → ℝ) (i j : I) := (w i - w j) ^ 2 * B i j

/-- The first weighted absolute moment is controlled by the zeroth and
second moments. -/
theorem first_row {m w : I → ℝ} {B : I → I → ℝ} {R T : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, row m B i ≤ R) (ht : ∀ i, row m (second w B) i ≤ T) (i : I) :
    row m (first w B) i ≤ Real.sqrt (R * T) := by
  have hr0 : 0 ≤ row m B i := sum_nonneg fun j _ => mul_nonneg (hm j) (hb i j)
  have nn (j : I) : 0 ≤ m j * second w B i j :=
    mul_nonneg (hm j) (mul_nonneg (sq_nonneg _) (hb i j))
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul (hr i) (ht i) (sum_nonneg fun j _ => nn j) (hr0.trans (hr i)))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (hm j) (hb i j))
    (fun j _ => nn j) ?_
  intro j _
  simp only [first, second, mul_pow, sq_abs]
  exact le_of_eq (by ring)

/-- The three bounds in the cutoff argument in Lemma 9.2, in squared norm.
Here T can be chosen proportional to k^(-2/3) and R = 2. -/
theorem cutoff_bounds {m w : I → ℝ} {B H : I → I → ℝ} {R T : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hsym : ∀ i j, H i j = H j i) (h : ∀ i j, |B i j| ≤ H i j)
    (hr : ∀ i, row m H i ≤ R) (ht : ∀ i, row m (second w H) i ≤ T) (v : I → ℝ) :
    square m (act m B v) ≤ R ^ 2 * square m v ∧
    square m (act m (comm w B) v) ≤ (R * T) * square m v ∧
    square m (act m (comm w (comm w B)) v) ≤ T ^ 2 * square m v := by
  have nn : ∀ i j, 0 ≤ H i j := fun i j => (abs_nonneg _).trans (h i j)
  refine ⟨schur hm hR hsym h hr v, ?_, ?_⟩
  · have s₁ : ∀ i j, first w H i j = first w H j i := by
      intro i j
      unfold first
      rw [abs_sub_comm, hsym i j]
    have b₁ : ∀ i j, |comm w B i j| ≤ first w H i j := by
      intro i j
      rw [comm, abs_mul, first]
      exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
    have a := schur hm (Real.sqrt_nonneg _) s₁ b₁ (first_row hm nn hr ht) v
    rwa [Real.sq_sqrt (mul_nonneg hR hT)] at a
  · have s₂ : ∀ i j, second w H i j = second w H j i := by
      intro i j
      unfold second
      rw [hsym i j]; ring
    have b₂ : ∀ i j, |comm w (comm w B) i j| ≤ second w H i j := by
      intro i j
      simp only [comm, second, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (w i - w j))]
      exact mul_le_mul_of_nonneg_left (h i j) (sq_nonneg _)
    exact schur hm hT s₂ b₂ ht v

/-- Representatives of the patches cause an additive distance error ε.
Its contribution to the second moment is at most 2 L² ε² R. -/
theorem cutoff_moment {m w : I → ℝ} {H dist : I → I → ℝ} {R T L ε : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hH : ∀ i j, 0 ≤ H i j)
    (hr : ∀ i, row m H i ≤ R)
    (ht : ∀ i, ∑ j, m j * (dist i j ^ 2 * H i j) ≤ T)
    (hw : ∀ i j, |w i - w j| ≤ L * (dist i j + ε)) (i : I) :
    row m (second w H) i ≤ 2 * L ^ 2 * (T + ε ^ 2 * R) := by
  have h (j : I) : (w i - w j) ^ 2 ≤ 2 * L ^ 2 * (dist i j ^ 2 + ε ^ 2) := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (hw i j) 2
    rw [sq_abs] at a
    linarith only [a, sq_nonneg (L * (dist i j - ε))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (ht i) (mul_le_mul_of_nonneg_left (hr i) (sq_nonneg ε))) (by positivity))
  unfold row second
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have a := mul_le_mul_of_nonneg_left (h j) (mul_nonneg (hm j) (hH i j))
  linarith only [a]

/-- A nonzero first and second commutator on two sites. -/
example :
    let w : Fin 2 → ℝ := ![0, 1]
    let B : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
    comm w B 0 1 = -1 ∧ comm w (comm w B) 0 1 = 1 := by
  norm_num [comm]

end Surface

end QuarticField
end
