-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open Finset
variable {I : Type*} [Fintype I]

def row (m : I → ℝ) (G : I → I → ℝ) (i : I) := ∑ j, m j * G i j

def form (m : I → ℝ) (C : I → I → ℝ) (v : I → ℝ) :=
  ∑ i, ∑ j, m i * m j * (C i j * v i * v j)

def energy (m : I → ℝ) (G : I → I → ℝ) (v : I → ℝ) :=
  ∑ i, ∑ j, m i * m j * (G i j * (v i - v j) ^ 2)

def diagonalSum (m : I → ℝ) (G : I → I → ℝ) (v : I → ℝ) :=
  ∑ i, (m i * v i ^ 2) * row m G i

theorem square_nonneg {m : I → ℝ} (hm : ∀ i, 0 ≤ m i) (v : I → ℝ) :
    0 ≤ square m v := sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)

theorem diagonal_bound {m : I → ℝ} {G : I → I → ℝ} {r : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, row m G i ≤ r) (v : I → ℝ) :
    diagonalSum m G v ≤ square m v * r := by
  unfold diagonalSum square
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (mul_nonneg (hm i) (sq_nonneg _))

theorem diagonal_twice (m : I → ℝ) {G : I → I → ℝ} (sym : ∀ i j, G i j = G j i)
    (v : I → ℝ) :
    2 * diagonalSum m G v =
      ∑ i, ∑ j, m i * m j * (G i j * (v i ^ 2 + v j ^ 2)) := by
  have lhs : diagonalSum m G v = ∑ i, ∑ j, m i * m j * (G i j * v i ^ 2) := by
    unfold diagonalSum row
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have rhs : diagonalSum m G v = ∑ i, ∑ j, m i * m j * (G i j * v j ^ 2) := by
    rw [lhs, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sym j i]; ring
  simp only [mul_add, sum_add_distrib, ← lhs, ← rhs, two_mul]

theorem energy_identity (m : I → ℝ) {G : I → I → ℝ} (sym : ∀ i j, G i j = G j i)
    (v : I → ℝ) :
    energy m G v = 2 * diagonalSum m G v - 2 * form m G v := by
  rw [diagonal_twice _ sym]
  unfold energy form
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Pointwise sum of squares behind the uniform quarter coefficient.
Only the majorizing kernel is required to be symmetric. -/
theorem form_add_energy {m : I → ℝ} {G C : I → I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (sym : ∀ i j, G i j = G j i) (hc : ∀ i j, 0 ≤ C i j)
    (hCG : ∀ i j, C i j ≤ G i j) (v : I → ℝ) :
    4 * form m C v + energy m G v ≤ 4 * diagonalSum m G v := by
  conv_rhs => rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, diagonal_twice _ sym]
  unfold form energy
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hp := mul_nonneg (mul_nonneg (hm i) (hm j))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr (hCG i j)) (sq_nonneg (v i + v j)))
      (mul_nonneg (hc i j) (sq_nonneg (v i - v j))))
  linarith only [hp]

/-- Section 4. The upper bound for each weighted row is 1/k + A√k/k².
This form of the error applies also to nonuniform surface masses. -/
theorem weighted_hessian {m : I → ℝ} {G C : I → I → ℝ} {k A : ℝ}
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (sym : ∀ i j, G i j = G j i)
    (hc : ∀ i j, 0 ≤ C i j) (hCG : ∀ i j, C i j ≤ G i j)
    (hr : ∀ i, row m G i ≤ 1/k + A * Real.sqrt k / k^2) (v : I → ℝ) :
    -A * Real.sqrt k * square m v + k^2 / 4 * energy m G v ≤
      k * square m v - k^2 * form m C v := by
  have h := (form_add_energy hm sym hc hCG v).trans
    (mul_le_mul_of_nonneg_left (diagonal_bound hm hr v) (by norm_num))
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  rw [show k^2 * (4 * (square m v * (1/k + A * Real.sqrt k / k^2))) =
    4 * (k + A * Real.sqrt k) * square m v by field_simp] at hs
  linarith only [hs]

variable {B : Type*}

def samePatch (patch : I → B) (i j : I) : ℝ := if patch i = patch j then 1 else 0

omit [Fintype I] in
theorem samePatch_symm (patch : I → B) (i j : I) :
    samePatch patch i j = samePatch patch j i := by
  unfold samePatch
  simp [eq_comm]

theorem patch_form_zero {m v : I → ℝ} {patch : I → B}
    (hv : ∀ i, ∑ j, m j * samePatch patch i j * v j = 0) :
    form m (samePatch patch) v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  calc
    _ = (m i * v i) * ∑ j, m j * samePatch patch i j * v j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hv i, mul_zero]

theorem patch_energy {m v : I → ℝ} {patch : I → B} {b k : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hmass : ∀ i, b / k^2 ≤ row m (samePatch patch) i)
    (hv : ∀ i, ∑ j, m j * samePatch patch i j * v j = 0) :
    2 * (square m v * (b / k^2)) ≤ energy m (samePatch patch) v := by
  rw [energy_identity m (samePatch_symm patch), patch_form_zero hv, mul_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold square diagonalSum
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmass i) (mul_nonneg (hm i) (sq_nonneg _))

theorem energy_compare {m : I → ℝ} {G H : I → I → ℝ} {r : ℝ}
    (hm : ∀ i, 0 ≤ m i) (h : ∀ i j, r * H i j ≤ G i j) (v : I → ℝ) :
    r * energy m H v ≤ energy m G v := by
  unfold energy
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have z := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h i j) (sq_nonneg (v i - v j))) (mul_nonneg (hm i) (hm j))
  linarith only [z]

/-- If each patch has mass at least b/k², G ≥ d k on its pairs, and the
weighted average of v vanishes on every patch, the Hessian gains b d k/2. -/
theorem patch_coercivity {m v : I → ℝ} {G C : I → I → ℝ} {k A b d : ℝ}
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (sym : ∀ i j, G i j = G j i)
    (hc : ∀ i j, 0 ≤ C i j) (hCG : ∀ i j, C i j ≤ G i j)
    (hr : ∀ i, row m G i ≤ 1/k + A * Real.sqrt k / k^2)
    (patch : I → B) (hd : 0 ≤ d)
    (hmass : ∀ i, b / k^2 ≤ row m (samePatch patch) i)
    (hnear : ∀ i j, patch i = patch j → d * k ≤ G i j)
    (hv : ∀ i, ∑ j, m j * samePatch patch i j * v j = 0) :
    (b*d*k/2 - A * Real.sqrt k) * square m v ≤
      k * square m v - k^2 * form m C v := by
  have hlow : ∀ i j, (d*k) * samePatch patch i j ≤ G i j := by
    intro i j
    unfold samePatch
    split_ifs with h
    · rw [mul_one]; exact hnear i j h
    · rw [mul_zero]; exact (hc i j).trans (hCG i j)
  have h := (mul_le_mul_of_nonneg_left (patch_energy hm hmass hv) (mul_nonneg hd hk.le)).trans
    (energy_compare hm hlow v)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ k^2/4 by positivity)
  rw [show k^2/4 * (d*k * (2 * (square m v * (b / k^2)))) =
      b*d*k/2 * square m v by field_simp; ring] at h'
  exact le_trans (by linarith only [h']) (weighted_hessian hk hm sym hc hCG hr v)

/-- A strictly positive gap with unequal masses and nonconstant zero-mean data. -/
theorem two_point_example :
    let m : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![2, -1]
    let C : Fin 2 → Fin 2 → ℝ := fun _ _ => 1/6
    0 < square m v ∧
    (3 * (1/3) * 1 / 2 - 0 * Real.sqrt 1) * square m v ≤
      1 * square m v - 1^2 * form m C v := by
  intro m v C
  constructor
  · norm_num [square, Fin.sum_univ_two, m, v]
  · apply patch_coercivity (G := fun _ _ => 1/3) (patch := fun _ => ())
    all_goals norm_num [row, samePatch, Fin.sum_univ_two, m, C, v]

end Surface

end QuarticField
end
