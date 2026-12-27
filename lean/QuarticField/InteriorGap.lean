-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Shifted

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Shifted
open BlockChart BoundaryCost
variable {n R : ℕ}

theorem cube_iff {x : Site} : x ∈ cube n R ↔
    ∀ i, 1-(R:ℤ)*2^(n+1) ≤ x i ∧ x i ≤ (R:ℤ)*2^(n+1)-1 := by
  rw [cube, Finset.mem_Icc]
  exact forall_and.symm

theorem cube_mono {S : ℕ} (h : R ≤ S) : cube n R ⊆ cube n S := by
  intro x hx
  have hh := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h)
    (show (0:ℤ) ≤ 2^(n+1) by positivity)
  exact cube_iff.mpr fun i => by have := cube_iff.mp hx i; omega

theorem face {y : Site} (hy : y ∈ exteriorSites (cube n R)) (i : Fin 3) :
    -((R:ℤ)*2^(n+1)) ≤ y i ∧ y i ≤ (R:ℤ)*2^(n+1) := by
  obtain ⟨x,hx,hs⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hy).1
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
  have h := cube_iff.mp hx i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> by_cases e : i = j <;> simp [shift, e] at h ⊢ <;> omega

theorem room {x z : Site} (hx : x ∈ cube n R) (hz : z ∈ cube n R) :
    Room (cube n (2*R)) (cube n (4*R)) (x-z) := by
  constructor
  · intro y hy
    refine cube_iff.mpr fun i => ?_
    have h := cube_iff.mp hy i
    have h1 := cube_iff.mp hx i
    have h2 := cube_iff.mp hz i
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, Pi.add_apply, Pi.sub_apply] at h ⊢
    omega
  · intro y hy
    refine cube_iff.mpr fun i => ?_
    have h := face hy i
    have h1 := cube_iff.mp hx i
    have h2 := cube_iff.mp hz i
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, Pi.add_apply, Pi.sub_apply] at h ⊢
    omega

theorem pin_eq (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    cutVolume p n (Cut.freeBonds n B) (PinOrder.source p n B η) =
      (cutPinned p n B η).toMeasure := by
  rw [cutVolume, Comparison.rangeSet, admitted_eq]
  rfl

/-- Every translated comparison, for each sign on the larger cube. -/
theorem translated (p : Parameters) (x : ↥(cube n (4*R))) (hx : x.val ∈ cube n R)
    (z : ↥(cube n R)) (b : Bool) :
    let j : ↥(cube n (2*R)) := ⟨z.val,cube_mono (by omega) z.property⟩
    mean p n (2*R) false j ≤ mean p n (4*R) b x ∧
      mean p n (4*R) b x ≤ mean p n (2*R) true j := by
  let η := fixedPins n (4*R) b
  let c := chart (room hx z.property) p n η
  let j : ↥(cube n (2*R)) := ⟨z.val,cube_mono (by omega) z.property⟩
  have he : (c.e j).val = x := Subtype.ext (show z.val + (x.val-z.val) = x.val by abel)
  have h := c.between (fun i k => Cut.bonds_symm _ i.val k.val) j
  dsimp only at h
  rw [pin_eq,he] at h
  exact h

def expand (z : ↥(cube n R)) : ↥(cube n (2*R)) :=
  ⟨z.val,cube_mono (by omega) z.property⟩

theorem comparison (p : Parameters) (x : ↥(cube n (4*R))) (hx : x.val ∈ cube n R)
    (z : ↥(cube n R)) : gap p n (4*R) x ≤ gap p n (2*R) (expand z) :=
  sub_le_sub (translated p x hx z true).2 (translated p x hx z false).1

theorem volume_lower (n : ℕ) (hR : 0 < R) :
    (R:ℝ)^3 ≤ mesh n^3 * (Fintype.card ↥(cube n R):ℝ) := by
  have hc : (R * 2^(n+1))^3 ≤ (cube n R).card := by
    unfold cube
    simp only [Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    have hpos : 0 < (R:ℤ)*2^(n+1) := by positivity
    rw [← Int.ofNat_le]
    push_cast
    omega
  rw [Fintype.card_coe]
  have he : (R:ℝ)^3 = mesh n^3 * (((R:ℝ) * 2^(n+1))^3) := by
    rw [← mul_pow,mesh,inv_pow,mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
  exact he.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (pow_pos (mesh_pos n) _).le)

theorem card_pos (n : ℕ) (hR : 0 < R) : 0 < (Fintype.card ↥(cube n R):ℝ) := by
  have h := (show (0:ℝ) < (R:ℝ)^3 by positivity).trans_le (volume_lower n hR)
  exact pos_of_mul_pos_right h (pow_pos (mesh_pos n) _).le

theorem from_average {p : Parameters} (hR : 0 < R) {C : ℝ}
    (ha : (∑ z : ↥(cube n R), gap p n (2*R) (expand z)) / (Fintype.card ↥(cube n R):ℝ) ≤ C)
    (x : ↥(cube n (4*R))) (hx : x.val ∈ cube n R) : gap p n (4*R) x ≤ C := by
  have : Nonempty ↥(cube n R) := Fintype.card_pos_iff.mp (by exact_mod_cast card_pos n hR)
  exact pointwise (comparison p x hx) ha

end Shifted

end QuarticField
end
