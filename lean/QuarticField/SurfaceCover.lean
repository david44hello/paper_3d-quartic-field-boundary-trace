-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Quarter

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Comparison
variable {n R : ℕ}

def centers (R : ℕ) : Finset Site :=
  (Geometry.cube (4*R)).filter fun x => Geometry.radius x = 4*R

theorem centers_card (hr : 0 < R) : (centers R).card ≤ 650*R^2 := by
  let f := fun j : ↥(Geometry.cube (4*R)) => j.val
  have h := Geometry.shell_card f Subtype.val_injective (4*R)
  have he : (centers R).card ≤
      (Finset.univ.filter fun j => Geometry.radius (f j) = 4*R).card := by
    apply Finset.card_le_card_of_surjOn f
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x,h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,rfl⟩
  refine (he.trans h).trans ?_
  have h1 : 4*R+1 ≤ 5*R := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans_eq (by ring)

theorem in_center {c : Site} (h : c ∈ centers R) (i) : |(c i : ℝ)| ≤ 4*R := by
  have he := (Finset.mem_filter.mp h).2
  have hi := Critical.radius_le.mp he.le i
  exact_mod_cast (show |c i| ≤ 4*(R:ℤ) by rcases abs_choice (c i) with h|h <;> omega)

theorem buffer (n : ℕ) (hr : 0 < R) : buffered n (centers R) (cube n (2*R)) := by
  intro c hc z hz
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [mem_cube (by omega : 0 < 2*R),pi_norm_lt_iff (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_lt]
  have h1 := abs_le.mp (hz i)
  have h2 := abs_le.mp (in_center hc i)
  push_cast
  constructor <;> linarith

theorem mesh_width (n R : ℕ) :
    mesh n * (((R:ℤ) * 2^(n+1) : ℤ) : ℝ) = R := by
  push_cast
  rw [mesh, inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem near_face {z : Site} (hz : z ∈ exteriorSites (cube n R)) :
    (∀ i, |point n z i| ≤ R) ∧ ∃ i, |point n z i| = R := by
  have he (i) : |point n z i| ≤ R := by
    have hb := Shifted.face hz i
    have h : |(z i:ℝ)| ≤ (((R:ℤ) * 2^(n+1) : ℤ) : ℝ) := by exact_mod_cast abs_le.mpr hb
    rw [point,abs_mul, abs_of_pos (mesh_pos n)]
    exact (mul_le_mul_of_nonneg_left h (mesh_pos n).le).trans_eq (mesh_width n R)
  refine ⟨he,?_⟩
  by_contra! h
  apply (Finset.mem_sdiff.mp hz).2
  refine Shifted.cube_iff.mpr fun i => ?_
  have hi := lt_of_le_of_ne (he i) (h i)
  rw [point,abs_mul, abs_of_pos (mesh_pos n),← mesh_width n R,
    mul_lt_mul_iff_right₀ (mesh_pos n)] at hi
  have h' : |z i| < (R:ℤ) * 2^(n+1) := by exact_mod_cast hi
  rw [abs_lt] at h'
  omega

theorem cover {z : Site} (hz : z ∈ exteriorSites (cube n R)) :
    inCells n (centers R) z := by
  let c : Site := fun i => ⌊4 * point n z i + 1/2⌋
  have he (i) : |4 * point n z i - c i| ≤ 1/2 := by
    unfold c
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le (4 * point n z i + 1/2),
      Int.lt_floor_add_one (4 * point n z i + 1/2)]
  obtain ⟨ha,i,hi⟩ := near_face hz
  have hu : Geometry.radius c ≤ 4*R := by
    rw [Critical.radius_le]
    intro j
    have h : |(c j:ℝ)| < 4*R+1 := by
      rw [abs_lt]
      have h1 := abs_le.mp (he j)
      have h2 := abs_le.mp (ha j)
      constructor <;> linarith
    have h' : |c j| < 4*(R:ℤ)+1 := by exact_mod_cast h
    rw [← Int.natCast_natAbs] at h'
    omega
  have hl : 4*R ≤ Geometry.radius c := by
    have h := Critical.radius_le.mp (le_refl (Geometry.radius c)) i
    have h' : 4*(R:ℝ) < |(c i:ℝ)| + 1 := by
      have hh := abs_sub_abs_le_abs_sub (4*point n z i) (c i:ℝ)
      rw [abs_mul,hi,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
      linarith only [hh, he i]
    have h'' : 4*(R:ℤ) < |c i| + 1 := by exact_mod_cast h'
    rcases abs_choice (c i) with h|h <;> omega
  exact ⟨c, Finset.mem_filter.mpr ⟨(Geometry.mem_cube _ _).mpr hu,le_antisymm hu hl⟩,he⟩

theorem fits_big (n : ℕ) (hr : 0 < R) : TorusChart.Fits n (4*R-1) (cube n (2*R)) := by
  intro i hi
  have h := radius_bound hi
  have h1 := Critical.room (n := n) (eight hr).ge
  rw [show Critical.width n (2*R) = 2*Critical.width n R by unfold Critical.width; ring] at h
  have h2 : 0 < Critical.width n R := by unfold Critical.width; positivity
  omega

theorem room_big (n : ℕ) (hr : 0 < R) : Shifted.Room (cube n R) (cube n (2*R)) 0 := by
  constructor
  · intro i hi
    rw [add_zero]
    exact Shifted.cube_mono (by omega) hi
  · intro j hj
    rw [add_zero]
    obtain ⟨c,hc,he⟩ := cover hj
    exact buffer n hr c hc j fun i => (he i).trans (by norm_num)

end BoundaryCost

end QuarticField
end
