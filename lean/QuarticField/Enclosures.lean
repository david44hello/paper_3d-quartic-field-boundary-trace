-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Buffered
open Finset

variable {I : Type} [Fintype I] {n : ℕ}
def ringSet (J : I → I → ℝ) (B : Finset I) :=
  B ∪ B.biUnion (fun i => Finset.univ.filter (fun j => J i j ≠ 0))

theorem ring_size {J : I → I → ℝ} {n : ℕ} (B : Finset I)
    (h : ∀ i j, J i j ≠ 0 → J i j = mesh n)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n) :
    (ringSet J B).card ≤ 7 * B.card := by
  have hc (i) : (Finset.univ.filter (fun j => J i j ≠ 0)).card ≤ 6 := by
    let A := Finset.univ.filter (fun j => J i j ≠ 0)
    have he : (A.card : ℝ) * mesh n = ∑ j, J i j := by
      rw [← nsmul_eq_mul, ← sum_const]
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : J i j = 0
      · simp [hj]
      · rw [ite_eq_left hj, h i j hj]
    exact_mod_cast le_of_mul_le_mul_right (he.trans_le (hd i)) (mesh_pos n)
  unfold ringSet
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add le_rfl Finset.card_biUnion_le).trans ?_)
  have ht := Finset.sum_le_sum (s := B) fun i _ => hc i
  rw [sum_const, smul_eq_mul] at ht
  omega

def enclose (J : I → I → ℝ) (h : I → ℝ) (B : Finset I)
    (hs : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n) (hc : Cut.FieldCap J h (mesh n)) : Window n I where
  J := J
  h := h
  symm := hs
  nn := hn
  degree := hd
  cap := hc
  A i := i ∈ B
  S := ringSet J B
  subset _ hi := Finset.mem_union.mpr (.inl hi)
  buffer i j hi hj := by
    by_contra hne
    exact hj (Finset.mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hi,
      mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩)))

theorem pinned_window (p : Parameters) (F : Finset Site) {η : Pins F}
    (hη : admissible n η) (hp : |p.field| ≤ (mesh n ^ 2)⁻¹) (B : Finset (↥F)) :
    ∃ W : Window n (↥F), W.full p = (pinned p n F η).toMeasure ∧
      W.A = (fun i => i ∈ B) ∧ W.S.card ≤ 7*B.card := by
  have hdis : Disjoint F (exteriorSites F) := by
    rw [Finset.disjoint_left]
    exact fun i hi h => (Finset.mem_sdiff.mp h).2 hi
  have he := Cut.effective_cap hdis (g := fun _ => p.field) (fun _ => hp) hη
  refine ⟨enclose _ _ B (fun i j => Cut.bonds_symm n i.val j.val)
    (fun i j => Cut.bonds_nonneg n i.val j.val) (Cut.row_cap n F) he, rfl, rfl,
    ring_size B ?_ (Cut.row_cap n F)⟩
  intro i j h
  unfold Cut.freeBonds interaction at *
  split at h
  · exact ite_eq_left (by assumption)
  · contradiction

theorem torus_window (p : Parameters) (s : ℕ)
    (hp : |p.field| ≤ (mesh n ^ 2)⁻¹) (B : Finset (Torus n s)) :
    ∃ W : Window n (Torus n s), W.full p = (periodic p n s).toMeasure ∧
      W.A = (fun i => i ∈ B) ∧ W.S.card ≤ 7*B.card := by
  have ha := mesh_pos n
  have hd : ∀ i : Torus n s, ∑ j, interaction n adj i j ≤ 6*mesh n :=
    fun i => Cut.bonds_le n i Finset.univ
  let h := fun _ : Torus n s => mesh n ^ 3 * p.field + 0
  have hc : Cut.FieldCap (interaction n adj) h (mesh n) := by
    intro i
    have hr := (div_le_iff₀ ha).mpr (hd i)
    unfold h
    rw [add_zero, abs_mul, abs_of_pos (pow_pos ha _)]
    exact (mul_le_mul_of_nonneg_left hp (pow_pos ha _).le).trans
      (le_trans (le_of_eq (show mesh n^3 * (mesh n ^ 2)⁻¹ = mesh n by field_simp))
        (le_add_of_nonneg_right (sub_nonneg.mpr hr)))
  refine ⟨enclose _ h B (Cut.bonds_symm n) (Cut.bonds_nonneg n) hd hc, rfl, rfl,
    ring_size B ?_ hd⟩
  intro i j he
  unfold interaction at he ⊢
  split at he
  · exact ite_eq_left (by assumption)
  · contradiction

/-- The error at a fixed physical size is uniform over every
enclosing graph and all the remote boundary values. -/
theorem fixed_region (p : Parameters) (spin : Inputs.SpinInequalities)
    (R : ℕ) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (I V : Type) [Fintype I] [Fintype V]
      (W : Window n I) (Z : Window n V),
      W.S.card ≤ 7 * (cube n R).card → Z.S.card ≤ 7 * (cube n R).card →
      ∀ (F : (I → ℝ) → ℝ) (G : (V → ℝ) → ℝ), Measurable F → Measurable G →
      (∀ φ, |F φ| ≤ 1) → (∀ ψ, |G ψ| ≤ 1) →
      (∀ y ∈ W.outer, ∀ z ∈ Z.outer, W.given p F y ≤ C * Z.given p G z) →
      (∫ φ, F φ ∂W.full p) ≤ C * (∫ ψ, G ψ ∂Z.full p) + ε := by
  obtain ⟨c,hpos,h⟩ := uncut p spin
  have ht := (cut_error_vanishes R hpos).const_mul (14*(1+C))
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds he)] with n hn hε
  intro I V _ _ W Z hW hZ F G hf hg hF hG h
  refine (hn I V W Z C hc F G hf hg hF hG h).trans (add_le_add le_rfl ?_)
  have hu : (W.S.card : ℝ) ≤ 7 * (cube n R).card := by exact_mod_cast hW
  have hv : (Z.S.card : ℝ) ≤ 7 * (cube n R).card := by exact_mod_cast hZ
  have H := add_le_add hu (mul_le_mul_of_nonneg_left hv hc)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 4 by norm_num))
    (Real.exp_pos (-c / Real.sqrt (mesh n))).le).trans (le_trans (le_of_eq (by ring)) hε.le)

end Buffered

end QuarticField
end
