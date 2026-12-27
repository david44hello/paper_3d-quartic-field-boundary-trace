-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Geometry
open Finset

theorem mem_cube (x : Site) (r : ℕ) : x ∈ cube r ↔ radius x ≤ r := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, radius, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i => by omega

theorem cube_card (r : ℕ) : (cube r).card = (2*r+1)^3 := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

variable {I : Type} [Fintype I]

theorem shell_card (f : I → Site) (hf : Function.Injective f) (r : ℕ) :
    (Finset.univ.filter fun y => radius (f y) = r).card ≤ 26 * (r+1)^2 := by
  cases r with
  | zero =>
    refine (card_le_card_of_injOn (t := cube 0) f ?_ hf.injOn).trans ?_
    · exact fun y h => (mem_cube _ _).mpr (mem_filter.mp h).2.le
    · rw [cube_card]; norm_num
  | succ r =>
    have sub : cube r ⊆ cube (r+1) := fun x hx =>
      (mem_cube _ _).mpr ((mem_cube _ _).mp hx |>.trans (Nat.le_succ _))
    refine (card_le_card_of_injOn (t := cube (r+1) \ cube r) f ?_ hf.injOn).trans ?_
    · intro y h
      have he := (mem_filter.mp h).2
      simp only [Finset.mem_coe, Finset.mem_sdiff, mem_cube, he]
      omega
    · rw [card_sdiff_of_subset sub, cube_card, cube_card, Nat.sub_le_iff_le_add]
      nlinarith [Nat.zero_le (r^2), Nat.zero_le r]

variable {n s : ℕ}

theorem lift_inj (x : Torus n s) : Function.Injective (lift x) := by
  intro y z h
  funext i
  have he : x i - y i = x i - z i := ZMod.valMinAbs_inj.mp (congrFun h i)
  exact sub_right_inj.mp he

theorem radius_lt (x y : Torus n s) : radius (lift x y) < period n s := by
  have he : radius (lift x y) ≤ period n s / 2 :=
    Finset.sup_le fun i _ => ZMod.natAbs_valMinAbs_le (x i - y i)
  have := long n s
  omega

theorem radius_distance (x y : Torus n s) : mesh n * (radius (lift x y) : ℝ) ≤ distance x y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (lift x y i).natAbs)
  unfold radius
  rw [hi]
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun j => axis (x j - y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Uniform integrability on a physical torus of the square of the
pointwise majorant. The counting bound includes the singular cell. -/
theorem square_sum (x : Torus n s) (f : Torus n s → ℝ) {C : ℝ}
    (hf : ∀ y, 0 ≤ f y) (hb : ∀ y, f y * (distance x y + mesh n) ≤ C) :
    mesh n ^ 3 * (∑ y, f y ^ 2) ≤ 26 * C^2 * (side s : ℝ) := by
  have ha := mesh_pos n
  let g := fun y => radius (lift x y)
  have hs (r : ℕ) :
      mesh n ^ 3 * (∑ y ∈ Finset.univ.filter (fun z => g z = r), f y ^ 2) ≤
        26 * C^2 * mesh n := by
    let a := mesh n
    let t := (r : ℝ) + 1
    have ht : 0 < t := by unfold t; positivity
    have ha' : 0 < a := ha
    calc
      _ ≤ a^3 * (∑ _y ∈ Finset.univ.filter (fun z => g z = r), (C / (a*t))^2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => pow_le_pow_left₀ (hf y)
          ((le_div_iff₀ (mul_pos ha' ht)).mpr ?_) _) (pow_pos ha _).le
        have hr := (mem_filter.mp hy).2
        have hd : a*t ≤ distance x y + mesh n := by
          unfold t
          rw [← hr, mul_add, mul_one]
          exact add_le_add (radius_distance x y) le_rfl
        exact (mul_le_mul_of_nonneg_left hd (hf y)).trans (hb y)
      _ ≤ a^3 * ((26 * t^2) * (C / (a*t))^2) := by
        rw [sum_const, nsmul_eq_mul]
        have hc : ((Finset.univ.filter fun z => g z = r).card : ℝ) ≤ 26 * t^2 := by
          unfold t g
          exact_mod_cast shell_card (lift x) (lift_inj x) r
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
          (pow_pos ha' _).le
      _ = _ := by change _ = 26 * C^2 * a; field_simp
  have hg (y : Torus n s) (_ : y ∈ Finset.univ) : g y ∈ Finset.range (period n s) :=
    mem_range.mpr (radius_lt x y)
  rw [← sum_fiberwise_of_maps_to hg (fun y => f y^2), mul_sum]
  refine (sum_le_sum fun r _ => hs r).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mesh_period n s]
  ring

end Geometry

end QuarticField
end
