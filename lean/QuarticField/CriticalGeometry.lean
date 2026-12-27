-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalFourth
public import QuarticField.CubePair
public import QuarticField.Split

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open QuarticField.Geometry Split
variable {n s R : ℕ}

def half (n R : ℕ) := R * 2^n

theorem twice_half (n R : ℕ) : 2*half n R = width n R := by
  unfold half width; ring

theorem physical (n R : ℕ) : mesh n * width n R = (R:ℝ) := by
  simp only [mesh, width, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

def coord (x : Torus n s) : Site := fun i => (x i).valMinAbs

theorem coord_injective : Function.Injective (coord (n := n) (s := s)) := by
  intro x y e
  ext i
  exact ZMod.valMinAbs_inj.mp (congrFun e i)

def inner (R : ℕ) (x : Torus n s) := radius (coord x) < width n R
abbrev Core (n s R : ℕ) := In (inner (n := n) (s := s) R)

theorem room (hs : 8*R ≤ side s) : 8 * width n R ≤ period n s := by
  unfold width period
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hs

theorem unroll {x : Torus n s} {u : Site} (he : ∀ i, x i = (u i : ZMod _))
    (hb : 2 * radius u < period n s) : coord x = u := by
  funext i
  have hi : (u i).natAbs ≤ radius u := Finset.le_sup
    (f := fun j => (u j).natAbs) (Finset.mem_univ _)
  rw [coord, ZMod.valMinAbs_spec]
  exact ⟨he i, by simp only [Set.mem_Ioc]; omega⟩

theorem wrap_coord (x : Torus n s) : wrap n s (coord x) = x := by ext; simp [wrap,coord]

theorem radius_le {u : Site} {r : ℕ} :
    radius u ≤ r ↔ ∀ i, (u i).natAbs ≤ r := by simp [radius,Finset.sup_le_iff]

theorem radius_sub (u v : Site) : radius (u-v) ≤ radius u + radius v := by
  rw [radius_le]
  intro i
  have hu := radius_le.mp (le_refl (radius u)) i
  have hv := radius_le.mp (le_refl (radius v)) i
  rw [Pi.sub_apply]
  omega

theorem radius_neighbor {u v : Site} (h : adj u v) : radius v ≤ radius u + 1 := by
  obtain ⟨i,hi,he⟩ := h
  rw [radius_le]
  intro j
  have hu := radius_le.mp (le_refl (radius u)) j
  by_cases hj : j = i
  · subst j; omega
  rw [he j hj]; omega

theorem neighbor (hs : 8*R ≤ side s) {x y : Torus n s} (hx : inner R x)
    (h : adj x y) : adj (coord x) (coord y) := by
  obtain ⟨i,hi,ho⟩ := h
  obtain ⟨k,hk,he⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ y i = x i + (k : ZMod _) := by
    rcases hi with hi|hi
    · exact ⟨1,.inl rfl,by simpa using hi⟩
    · exact ⟨-1,.inr rfl,by simpa [sub_eq_add_neg] using hi⟩
  let u := Function.update (coord x) i (coord x i + k)
  have hu : adj (coord x) u := by
    refine ⟨i, ?_, fun j hj => by simp [u,hj]⟩
    rcases hk with hk|hk <;> simp [u,hk,sub_eq_add_neg]
  have h1 := radius_neighbor hu
  have hb := room (n := n) hs
  unfold inner at hx
  have eq : coord y = u := by
    apply unroll _ (by omega)
    intro j
    by_cases hj : j = i
    · subst j; simp [u, coord, he]
    · simp [u, hj, coord, ho _ hj]
  rwa [eq]

def sample (n s R : ℕ) (hR : 0 < R) (hs : 8*R ≤ side s) (w : Box (half n R)) : Core n s R :=
  ⟨wrap n s w.val, by
    have h0 := room (n := n) hs
    have h1 := twice_half n R
    have h2 := (Geometry.mem_cube _ _).mp w.property
    have h3 : 0 < width n R := by unfold width; positivity
    have he : coord (wrap n s w.val) = w.val := unroll (fun _ => rfl) (by omega)
    rw [inner, he]
    omega⟩

theorem sample_coord (hR : 0 < R) (hs : 8*R ≤ side s) (w : Box (half n R)) :
    coord (sample n s R hR hs w).val = w.val := by
  have h0 := room (n := n) hs
  have h1 := twice_half n R
  have h2 := (Geometry.mem_cube _ _).mp w.property
  have h3 : 0 < width n R := by unfold width; positivity
  exact unroll (fun _ => rfl) (by omega)

theorem sample_volume (n R : ℕ) :
    (R:ℝ)^3 ≤ mesh n^3 * (Fintype.card (Box (half n R)) : ℝ) := by
  rw [Fintype.card_coe, Geometry.cube_card, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← physical n R]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show width n R ≤ 2*half n R + 1 by rw [twice_half]; omega)) (mesh_pos _).le

end Critical

end QuarticField
end
