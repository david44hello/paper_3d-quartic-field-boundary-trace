-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Cutoff
public import QuarticField.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open Finset

variable {R : Type} [Ring R]

def neighbors (x : Fin 3 → R) : Finset (Fin 3 → R) :=
  univ.biUnion fun i => {x + Pi.single i 1, x - Pi.single i 1}

theorem card_neighbors (x : Fin 3 → R) : (neighbors x).card ≤ 6 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum fun i _ =>
      (Finset.card_insert_le _ _).trans (by simp)
    _ = 6 := by simp

theorem adj_mem {x y : Fin 3 → R} (h : adj x y) : y ∈ neighbors x := by
  obtain ⟨i, hi, hr⟩ := h
  refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hp | hm
  · left
    ext j
    by_cases hji : j = i
    · subst j; simp [hp]
    simp [hji, hr _ hji]
  · right
    ext j
    by_cases hji : j = i
    · subst j; simp [hm]
    simp [hji, hr _ hji]

theorem bonds_nonneg (n : ℕ) (x y : Fin 3 → R) : 0 ≤ interaction n adj x y := by
  unfold interaction
  split
  · exact (mesh_pos n).le
  · exact le_rfl

theorem bonds_symm (n : ℕ) (x y : Fin 3 → R) :
    interaction n adj x y = interaction n adj y x := by
  unfold interaction
  exact if_congr (⟨adj_symm, adj_symm⟩ : adj x y ↔ adj y x) rfl rfl

theorem bonds_le (n : ℕ) (x : Fin 3 → R) (F : Finset (Fin 3 → R)) :
    ∑ y ∈ F, interaction n adj x y ≤ 6 * mesh n := by
  have card : (F.filter (adj x)).card ≤ 6 :=
    (Finset.card_le_card (show F.filter (adj x) ⊆ neighbors x from fun _ h =>
      adj_mem (mem_filter.mp h).2)).trans (card_neighbors x)
  unfold interaction
  rw [← Finset.sum_filter (adj x) (fun _ => mesh n), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mesh_pos n).le

def effective (n : ℕ) (F P : Finset (Fin 3 → R)) (g : ↥F → ℝ) (η : ↥P → ℝ)
    (i : ↥F) : ℝ :=
  mesh n ^ 3 * g i + ∑ j : ↥P, interaction n adj i.val j.val * η j

theorem row_cap (n : ℕ) (F : Finset (Fin 3 → R)) (i : ↥F) :
    ∑ j, freeBonds n F i j ≤ 6*mesh n := by
  unfold freeBonds
  rw [Finset.sum_coe_sort F (interaction n adj i.val)]
  exact bonds_le _ _ _

/-- The free set and the pinned set can be arbitrary disjoint subsets.
Keeping the six-bond diagonal accounts also for neighbors fixed to zero. -/
theorem effective_cap {n : ℕ} {F P : Finset (Fin 3 → R)} (hd : Disjoint F P)
    {g : ↥F → ℝ} {η : ↥P → ℝ} (hg : ∀ i, |g i| ≤ (mesh n ^ 2)⁻¹)
    (hp : ∀ j, |η j| ≤ (mesh n)⁻¹) :
    FieldCap (freeBonds n F) (effective n F P g η) (mesh n) := by
  intro i
  have ha := mesh_pos n
  have hf : |mesh n ^ 3 * g i| ≤ mesh n := by
    rw [abs_mul, abs_of_pos (pow_pos ha _)]
    refine (mul_le_mul_of_nonneg_left (hg i) (pow_pos ha _).le).trans ?_
    exact le_of_eq (by field_simp)
  have hsum : (∑ j, freeBonds n F i j) +
      (∑ j : ↥P, interaction n adj i.val j.val) ≤ 6*mesh n := by
    unfold freeBonds
    rw [Finset.sum_coe_sort F (interaction n adj i.val),
      Finset.sum_coe_sort P (interaction n adj i.val), ← Finset.sum_union hd]
    exact bonds_le _ _ _
  unfold effective
  refine (abs_add_le _ _).trans (add_le_add hf ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : ↥P, interaction n adj i.val j.val * (mesh n)⁻¹ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (bonds_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hp j) (bonds_nonneg _ _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← div_eq_mul_inv, le_sub_iff_add_le, ← add_div, div_le_iff₀ ha]
      linarith only [hsum]

end Cut

end QuarticField
end
