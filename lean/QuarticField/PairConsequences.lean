-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inner

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace ReferencePair
open PeriodicMass Threshold Inputs Surface QuarticField.Geometry

variable {n s : ℕ} {p : Parameters}

/-- The first bound in Lemma 3.1 at every fixed even side and mass. -/
def Bound (p : Parameters) : Prop :=
  ∀ m : ℝ, ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : Torus n s,
    |base {p with mass := m} n s x y - green n (lift x y)| ≤ C

theorem chi_le (m : ℝ) {C : ℝ} (h : ∀ x y : Torus n s,
    |base {p with mass := m} n s x y - green n (lift x y)| ≤ C) :
    chi p m n s ≤ 1 + C * (side s : ℝ)^3 := by
  have ht := (Free.green_summable n).sum_le_tsum
    (Finset.univ.image (lift (0 : Torus n s))) (fun x _ => Free.nonnegative n x)
  rw [Finset.sum_image (lift_inj _).injOn] at ht
  have hmass := (mul_le_mul_of_nonneg_left ht (pow_pos (mesh_pos n) 3).le).trans_eq
    (Free.green_mass n)
  have hp (y : Torus n s) :=
    sub_le_iff_le_add'.mp (abs_le.mp (h 0 y)).2
  have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ => hp y
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold chi susceptibility
  simp_rw [base_eq] at hs
  refine (mul_le_mul_of_nonneg_left hs (pow_pos (mesh_pos n) 3).le).trans ?_
  rw [mul_add, ← mul_assoc, volume_eq s n]
  linarith only [hmass]

theorem Bound.finite (h : Bound p) : finiteSides p := by
  intro m s
  obtain ⟨C,_,hc⟩ := h m s
  exact ⟨_, hc.mono fun n hn => chi_le m hn⟩

theorem mass_change (p : Parameters) (n s : ℕ) (m t : ℝ) :
    base {p with mass := m+t} n s =
      torusPair {p with mass := m} (fun _ : Torus n s => mesh n^3) t := by
  have he : (fun _ : Torus n s => diagonal {p with mass := m+t} n) =
      fun _ => diagonal {p with mass := m} n + t*mesh n^3 := by
    ext; unfold diagonal Parameters.bare; dsimp; ring
  unfold base torusPair penalized
  rw [he]

theorem anti (spin : PairInequalities) (p : Parameters) (x y : Torus n s) :
    Antitone (fun m => base {p with mass := m} n s x y) := by
  intro a b hab
  have ht := penalty_antitone spin (fun _ => diagonal {p with mass := a} n)
    (Cut.bonds_symm n) (Cut.bonds_nonneg n) (mul_pos p.positive (pow_pos (mesh_pos n) 3))
    (m := fun _ => mesh n^3) (fun _ => (pow_pos (mesh_pos n) 3).le) x y (sub_nonneg.mpr hab)
  have h1 := congrFun (congrFun (mass_change p n s a (b-a)) x) y
  have h2 := congrFun (congrFun (mass_change p n s a 0) x) y
  rw [add_sub_cancel] at h1
  rw [add_zero] at h2
  exact h1.trans_le (ht.trans_eq h2.symm)

theorem comparison (spin : PairInequalities) (p : Parameters) : PairComparison p := by
  intro n s x a b hab
  have h := anti spin p 0 x hab
  dsimp only at h
  rw [base_eq, base_eq] at h
  exact h

theorem Bound.diagonal (h : Bound p) (spin : PairInequalities) (m : ℝ) (s : ℕ) :
    diagonalBound p s m := by
  obtain ⟨C,_,hc⟩ := h (m-1) s
  obtain ⟨D,_,hd⟩ := h (m+1) s
  refine ⟨max C D, ?_⟩
  filter_upwards [hc,hd] with n h1 h2
  intro a ha x
  have he : lift x x = 0 := by ext; simp [lift]
  have hu := (abs_le.mp (h1 x x)).2
  have hl := (abs_le.mp (h2 x x)).1
  rw [he] at hu hl
  have hl' := anti spin p x x (show a ≤ m+1 by linarith only [(abs_le.mp ha).2])
  have hu' := anti spin p x x (show m-1 ≤ a by linarith only [(abs_le.mp ha).1])
  have hm : moment p s n a x = base {p with mass := a} n s x x := by
    rw [base_eq, moment, torus]
    simp only [sq]
  rw [hm, abs_le]
  constructor <;> linarith only [hu,hl,hu',hl',le_max_left C D,le_max_right C D]

end ReferencePair

end QuarticField
end
