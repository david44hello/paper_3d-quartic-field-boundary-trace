-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Rows

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Geometry
open Finset

variable {n s r : ℕ}

def chart (x : Torus n s) (w : Box r) : Torus n s := fun i => x i - (w.val i : ZMod _)

theorem at_center (x : Torus n s) (r : ℕ) : chart x (center r) = x := by
  ext; simp [chart, center]

theorem coordinate_le (w : Box r) (i : Fin 3) : (w.val i).natAbs ≤ r :=
  (Finset.le_sup (f := fun j => (w.val j).natAbs) (Finset.mem_univ i)).trans
    ((mem_cube _ _).mp w.property)

theorem chart_lift (x : Torus n s) (h : extent n r ≤ 1/2) (w : Box r) :
    lift x (chart x w) = w.val := by
  have ha := mesh_pos n
  have hs : (2:ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
  have hr : 2*r < period n s := by
    have ht : (2:ℝ)*(r:ℝ) < period n s := by
      apply lt_of_mul_lt_mul_left _ ha.le
      rw [mesh_period]
      unfold extent at h
      linarith
    exact_mod_cast ht
  funext i
  rw [lift, chart, sub_sub_cancel, ZMod.valMinAbs_spec]
  have := coordinate_le w i
  exact ⟨rfl, by simp only [Set.mem_Ioc]; omega⟩

theorem chart_inj (x : Torus n s) (h : extent n r ≤ 1/2) :
    Function.Injective (chart (r := r) x) := by
  intro y z he
  apply Subtype.ext
  rw [← chart_lift x h y, he, chart_lift x h z]

theorem chart_adj (x : Torus n s) (u v : Box r) (h : adj u.val v.val) :
    adj (chart x u) (chart x v) := by
  obtain ⟨i,hi,hrest⟩ := h
  refine ⟨i, ?_, fun j hj => by simp [chart, hrest _ hj]⟩
  rcases hi with he | he
  · right; simp [chart, he, sub_add_eq_sub_sub]
  · left; simp [chart, he, sub_sub_eq_add_sub, add_sub_right_comm]

theorem chart_bonds (x : Torus n s) (u v : Box r) :
    interaction n adj u.val v.val ≤ interaction n adj (chart x u) (chart x v) := by
  by_cases h : adj u.val v.val
  · simp [interaction, h, chart_adj x u v h]
  · rw [show interaction n adj u.val v.val = 0 by simp [interaction, h]]
    exact Cut.bonds_nonneg _ _ _

theorem distance_symm (x y : Torus n s) : distance x y = distance y x := by
  unfold distance sqDist
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← neg_sub (y i) (x i), axis_neg]

theorem chart_near (x : Torus n s) (h : extent n r ≤ 1/2) (w : Box r) :
    distance x (chart x w) + mesh n ≤ 2 * extent n r := by
  have he : sqDist x (chart x w) ≤ 3 * (mesh n * r)^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, (mesh n * r)^2 := by
        refine sum_le_sum fun i _ => pow_le_pow_left₀ (axis_nonneg _) ?_ _
        apply mul_le_mul_of_nonneg_left _ (mesh_pos n).le
        change ((lift x (chart x w) i).natAbs : ℝ) ≤ r
        rw [chart_lift x h]
        exact_mod_cast coordinate_le w i
      _ = _ := by simp
  have ha := mesh_pos n
  have hd : distance x (chart x w) ≤ 2 * (mesh n * r) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, he.trans (by nlinarith [sq_nonneg (mesh n * r)])⟩
  unfold extent
  linarith

theorem chart_range (x y : Torus n s) (h : distance x y + mesh n ≤ extent n r) :
    ∃ w : Box r, chart x w = y ∧ w.val = lift x y := by
  have hx : radius (lift x y) ≤ r := by
    have hp := (add_le_add (radius_distance x y) le_rfl).trans h
    unfold extent at hp
    rw [mul_add, mul_one, add_le_add_iff_right] at hp
    exact_mod_cast (le_of_mul_le_mul_left hp (mesh_pos n))
  refine ⟨⟨lift x y, (mem_cube _ _).mpr hx⟩, ?_, rfl⟩
  ext i
  simp [chart, lift]

theorem choose_extent {n : ℕ} {t : ℝ} (h : mesh n ≤ t) :
    ∃ r, t ≤ extent n r ∧ extent n r ≤ 2*t := by
  have ha := mesh_pos n
  refine ⟨⌊t / mesh n⌋₊, ?_, ?_⟩
  · rw [extent, mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.lt_floor_add_one _).le
  · have hb := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (ha.le.trans h) ha.le))
    unfold extent
    linarith

end Geometry

end QuarticField
end
