-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Dirichlet
public import QuarticField.Absorb

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry Finset

variable {n s r m : ℕ} {x : Torus n s} {v : Torus n s → ℝ} {K δ : ℝ}

theorem Column.majorant (h : Column x r K v) (hk : 0 < K) (y : Torus n s) :
    v y ≤ K / rad x y := by
  rcases le_or_gt (radius x y) r with hr|hr
  · exact h.bound y hr
  · rw [h.zero y hr]
    exact div_nonneg hk.le (rad_pos _ _).le

theorem Column.compare (h : Column x r K v) (hk : 0 < K)
    (hδ : 0 < δ) (hr : δ ≤ extent n r) (y : Torus n s) :
    v y ≤ green n (lift x y) + 2*K/δ := by
  rcases le_or_gt (mesh n * (radius x y : ℝ)) (extent n r / 2) with hy|hy
  · have he := (abs_le.mp (h.near y hy)).1
    have hd := div_le_div_of_nonneg_left hk.le hδ hr
    rw [mul_div_assoc]
    linarith only [he,hd,div_pos hk hδ]
  have hd : δ/2 ≤ rad x y := by
    unfold rad
    rw [extent]
    linarith only [hr,hy,mesh_pos n]
  exact (h.majorant hk y).trans (le_add_of_nonneg_of_le (Free.nonnegative _ _)
    ((div_le_div_of_nonneg_left hk.le (by positivity : 0 < δ/2) hd).trans_eq (by ring)))

theorem Column.outer (h : Column x r K v) (y : Torus n s) (hy : r < radius x y) :
    residual (interaction n adj) v x y = ∑ u, interaction n adj y u * v u := by
  have hne : y ≠ x := by rintro rfl; rw [r_self] at hy; omega
  simp [residual, L, charge, hne, h.zero y hy]

theorem Column.residual_nn (h : Column x r K v) (y : Torus n s) :
    0 ≤ residual (interaction n adj) v x y := by
  rcases le_or_gt (radius x y) r with hy|hy
  · rw [residual, Pi.sub_apply, ← h.equation y hy, add_sub_cancel_left]
    exact mul_nonneg (pow_pos (mesh_pos n) _).le (h.nonneg _)
  rw [h.outer y hy]
  exact sum_nonneg fun u _ => mul_nonneg (Cut.bonds_nonneg _ _ _) (h.nonneg u)

/-- An exterior residual is supported on the next shell and each site
has at most six incoming edges of strength a. -/
theorem Column.residual_le (h : Column x r K v) (hk : 0 < K)
    (hδ : 0 < δ) (hr : δ ≤ extent n r) (y : Torus n s) :
    residual (interaction n adj) v x y ≤
      mesh n ^ 3 * v y + if radius x y = r+1 then 6*K*mesh n^2/δ^2 else 0 := by
  have ha := mesh_pos n
  rcases le_or_gt (radius x y) r with hy|hy
  · rw [residual, Pi.sub_apply, ← h.equation y hy, add_sub_cancel_left]
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [h.outer y hy, h.zero y hy, mul_zero, zero_add]
  have near (u : Torus n s) (hu : adj y u) : radius x y ≤ radius x u + 1 :=
    (r_triangle x u y).trans (Nat.add_le_add_left (adjacent (adj_symm hu)) _)
  split
  next he =>
    have hbound (u : Torus n s) : interaction n adj y u * v u ≤
        interaction n adj y u * (K * mesh n / δ^2) := by
      by_cases hu : adj y u
      · apply mul_le_mul_of_nonneg_left _ (Cut.bonds_nonneg _ _ _)
        rcases le_or_gt (radius x u) r with hin|hout
        · have hnear := near u hu
          exact (h.face u (by omega)).trans (div_le_div_of_nonneg_left (by positivity)
            (by positivity) (pow_le_pow_left₀ hδ.le hr _))
        · rw [h.zero _ hout]; positivity
      · simp [interaction, hu]
    refine (sum_le_sum fun u _ => hbound u).trans_eq ?_
    rw [← sum_mul, degree]
    ring
  next he =>
    refine le_of_eq (sum_eq_zero fun u _ => ?_)
    by_cases hu : adj y u
    · have hnear := near u hu
      rw [h.zero u (by omega), mul_zero]
    · simp [interaction, hu]

def smoothed (V : Fin m → Torus n s → ℝ) (y : Torus n s) := (∑ j, V j y) / m

theorem residual_average (hm : 0 < m) (x : Torus n s) (V : Fin m → Torus n s → ℝ)
    (y : Torus n s) :
    residual (interaction n adj) (smoothed V) x y =
      (∑ j, residual (interaction n adj) (V j) x y) / m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : L (interaction n adj) (smoothed V) y =
      (∑ j, L (interaction n adj) (V j) y) / m := by
    simp only [L, smoothed, ← sub_div, ← sum_sub_distrib, ← mul_div_assoc, ← sum_div,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [residual, Pi.sub_apply, hl, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm'.ne']

theorem mean_le (hm : 0 < m) (V : Fin m → Torus n s → ℝ) {y : Torus n s} {M : ℝ}
    (hb : ∀ j, V j y ≤ M) : smoothed V y ≤ M := by
  rw [smoothed, div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm M] using
    sum_le_sum (s := Finset.univ) (fun j _ => hb j)

theorem single_face (k : ℕ) (m : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    (∑ i : Fin m, if k = m+i.val+1 then B else 0) ≤ B := by
  by_cases h : ∃ i : Fin m, k = m+i.val+1
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [hi]
    intro j _ hj
    exact ite_eq_right (by intro he; apply hj; exact Fin.ext (by omega))
  push Not at h
  simpa only [h, ↓reduceIte, sum_const_zero] using hb

theorem smooth_error (hk : 0 < K) (hm : 0 < m) (hδ : 0 < δ)
    (hd : δ ≤ mesh n * m) {V : Fin m → Torus n s → ℝ}
    (h : ∀ i, Column x (m+i.val) K (V i)) (y : Torus n s) :
    residual (interaction n adj) (smoothed V) x y ∈
      Set.Icc 0 (mesh n^3 * (smoothed V y + 6*K/δ^3)) := by
  have ha := mesh_pos n
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr (i : Fin m) : δ ≤ extent n (m+i.val) := by
    unfold extent
    push_cast
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) i.val)]) ha.le)
  rw [residual_average hm, Set.mem_Icc]
  refine ⟨div_nonneg (sum_nonneg fun j _ => (h j).residual_nn y) hm'.le, ?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    (h i).residual_le hk hδ (hr i) y) hm'.le).trans ?_
  rw [sum_add_distrib, ← mul_sum, add_div, mul_add (mesh n^3) (smoothed V y), smoothed,
    ← mul_div_assoc]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (single_face (radius x y) m (by positivity)) hm'.le).trans ?_
  field_simp
  nlinarith

theorem smooth_nn (hk : 0 < K) (hm : 0 < m) {V : Fin m → Torus n s → ℝ}
    (h : ∀ i, Column x (m+i.val) K (V i)) (y : Torus n s) :
    0 ≤ smoothed V y ∧ smoothed V y ≤ K / rad x y :=
  ⟨div_nonneg (sum_nonneg fun j _ => (h j).nonneg _) (by positivity),
    mean_le hm _ (fun j => (h j).majorant hk y)⟩

end Infrared

end QuarticField
end
