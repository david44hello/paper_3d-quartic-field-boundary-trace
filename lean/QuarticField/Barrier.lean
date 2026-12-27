-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace QuarticField.Barrier

variable {ι : Type} [Fintype ι]

def applyOp (p : ι → ℝ) (J : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :=
  p i * v i + ∑ j, J i j * (v i - v j)

/-- The comparison principle on the collar. The potential may change sign. -/
theorem compare (p : ι → ℝ) (J : ι → ι → ℝ) (u b w : ι → ℝ)
    (collar : Set ι) (c M : ℝ) (hc : 0 < c) (hM : 1 < M * c)
    (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i ∈ collar, 0 < b i)
    (hbn : ∀ i, 0 ≤ b i) (hw : ∀ i ∈ collar, 0 < w i)
    (hout : ∀ i ∉ collar, u i ≤ M * b i)
    (hu : ∀ i ∈ collar, applyOp p J u i ≤ w i)
    (hbar : ∀ i ∈ collar, c * w i ≤ applyOp p J b i) :
    ∀ i, u i ≤ M * b i := by
  intro x
  by_contra! h
  have hx : x ∈ collar := by
    by_contra hn
    exact h.not_ge (hout _ hn)
  let C := Finset.univ.filter (· ∈ collar)
  have hmem (i : ι) : i ∈ C ↔ i ∈ collar := by simp [C]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image C (fun j => u j / b j) ⟨x, (hmem x).mpr hx⟩
  have hi' := (hmem i).mp hi
  let m := u i / b i
  have hMm : M < m := lt_of_lt_of_le ((lt_div_iff₀ (hb x hx)).mpr h)
    (hmax x ((hmem x).mpr hx))
  have hmc : 1 < m * c := hM.trans (mul_lt_mul_of_pos_right hMm hc)
  have hm : 0 < m := pos_of_mul_pos_left (by linarith : 0 < m * c) hc.le
  have eq : m * b i = u i := div_mul_cancel₀ _ (hb i hi').ne'
  have hall (j : ι) : u j ≤ m * b j := by
    by_cases hj : j ∈ collar
    · exact (div_le_iff₀ (hb j hj)).mp (hmax j ((hmem j).mpr hj))
    exact (hout j hj).trans (mul_le_mul_of_nonneg_right hMm.le (hbn j))
  have cmp : m * applyOp p J b i ≤ applyOp p J u i := by
    unfold applyOp
    rw [mul_add, Finset.mul_sum, mul_left_comm m (p i), eq]
    refine add_le_add le_rfl (Finset.sum_le_sum ?_)
    intro j _
    rw [mul_left_comm, mul_sub, eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hall j) _) (hJ i j)
  have bad := (mul_le_mul_of_nonneg_left (hbar i hi') hm.le).trans (cmp.trans (hu i hi'))
  rw [← mul_assoc] at bad
  exact (lt_of_eq_of_lt (one_mul (w i)).symm
    (mul_lt_mul_of_pos_right hmc (hw i hi'))).not_ge bad

end QuarticField.Barrier
end
