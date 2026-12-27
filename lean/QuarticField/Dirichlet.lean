-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Infrared

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry
variable {n s : ℕ}

theorem r_symm (x y : Torus n s) : radius x y = radius y x := by
  have he (i) : (lift x y i).natAbs = (lift y x i).natAbs := by
    rw [lift, lift, ← neg_sub (y i) (x i), ZMod.natAbs_valMinAbs_neg]
  simp only [radius, Geometry.radius, he]

theorem r_self (x : Torus n s) : radius x x = 0 := by
  have he : lift x x = 0 := by ext; simp [lift]
  simp [radius, he, Geometry.radius]

theorem rad_pos (x y : Torus n s) : 0 < rad x y := by
  have := mesh_pos n
  unfold rad extent; positivity

theorem r_triangle (x y z : Torus n s) :
    radius x z ≤ radius x y + radius y z := by
  rw [radius, Critical.radius_le]
  intro i
  have he := ZMod.natAbs_valMinAbs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at he
  exact (he.trans (Int.natAbs_add_le _ _)).trans (Nat.add_le_add
    (Critical.radius_le.mp (le_refl (radius x y)) i)
    (Critical.radius_le.mp (le_refl (radius y z)) i))

theorem adjacent {x y : Torus n s} (h : adj x y) : radius x y ≤ 1 := by
  obtain ⟨i,hi,ho⟩ := h
  rw [radius, Critical.radius_le]
  intro j
  rw [lift]
  by_cases he : j = i
  · subst j
    rcases hi with h|h
    · rw [h, show x i - (x i+1) = -1 by ring, neg_lift]; decide
    · rw [h, sub_sub_cancel, one_lift]; decide
  · simp [ho j he]

theorem distance_rad (x y : Torus n s) : distance x y + mesh n ≤ 2 * rad x y := by
  have he : sqDist x y ≤ 3*(mesh n * radius x y)^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, (mesh n * radius x y)^2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (axis_nonneg _) ?_ _
        apply mul_le_mul_of_nonneg_left _ (mesh_pos n).le
        have hi : (lift x y i).natAbs ≤ radius x y :=
          Finset.le_sup (f := fun j => (lift x y j).natAbs) (Finset.mem_univ _)
        change ((lift x y i).natAbs : ℝ) ≤ _
        exact_mod_cast hi
      _ = _ := by simp
  have ha := mesh_pos n
  have hd : distance x y ≤ 2*(mesh n * (radius x y : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, he.trans (by nlinarith [sq_nonneg (mesh n * radius x y)])⟩
  unfold rad extent
  linarith

end Infrared
namespace Inputs

end Inputs

end QuarticField
end
