-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry Surface Inputs

/- At a fixed mass, the meshes before the eventual bound have only
finitely many pairs in total. Enlarge the constant to include them. -/
private theorem pair_control_all_meshes {p : Parameters} {s : ℕ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, PairControl p n s C) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, PairControl p n s C := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let cost (n : ℕ) (z : Torus n s × Torus n s) :=
    let G := base p n s z.1 z.2
    max (G * (distance z.1 z.2 + mesh n)) |G - green n (lift z.1 z.2)|
  obtain ⟨B,hB⟩ := (Set.finite_range
    (fun i : Σ k : Fin N, Torus k.val s × Torus k.val s => cost i.1.val i.2)).bddAbove
  have upper (n : ℕ) (x y : Torus n s) : cost n (x,y) ≤ max B C := by
    rcases lt_or_ge n N with hn|hn
    · exact le_max_of_le_left (hB ⟨⟨⟨n,hn⟩,x,y⟩,rfl⟩)
    · exact le_max_of_le_right (max_le ((hN n hn).bound x y) ((hN n hn).difference x y))
  have hpos := hC.trans_le (le_max_right B C)
  exact ⟨_,hpos,fun n => ⟨hpos.le,fun x y => (max_le_iff.mp (upper n x y)).1,
    fun x y => (max_le_iff.mp (upper n x y)).2⟩⟩

/-- Lemma 3.1 on a closed mass interval. Only the two endpoint
estimates are needed, since the free kernel is independent of mass. -/
theorem pair_lemma_Icc {p : Parameters} {lo hi : ℝ}
    (spin : PairInequalities) (add : AddBonds)
    (domLo : GaussianDomination {p with mass := lo})
    (smallLo : SmallCubes {p with mass := lo})
    (domHi : GaussianDomination {p with mass := hi})
    (smallHi : SmallCubes {p with mass := hi})
    (dir : DirichletColumns) (bump : ChartMoments p) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ m ∈ Icc lo hi, PairControl {p with mass := m} n s C := by
  have moments (m : ℝ) : ChartMoments {p with mass := m} :=
    fun t j f hf => bump t j f hf
  obtain ⟨A,hA,hlo⟩ := pair_control_all_meshes
    (pair_lemma spin add domLo smallLo dir (moments lo) s)
  obtain ⟨B,_,hhi⟩ := pair_control_all_meshes
    (pair_lemma spin add domHi smallHi dir (moments hi) s)
  have hpos := hA.trans_le (le_max_left A B)
  refine ⟨max A B,hpos,fun n m hm => ⟨hpos.le,?_,?_⟩⟩
  · intro x y
    have hd : 0 ≤ distance x y + mesh n := add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_right (ReferencePair.anti spin p x y hm.1)
      hd).trans ((hlo n).bound x y))
  · intro x y
    have lower := (abs_le.mp ((hhi n).difference x y)).1
    have upper := (abs_le.mp ((hlo n).difference x y)).2
    exact abs_le.mpr ⟨((neg_le_neg (le_max_right A B)).trans lower).trans
      (sub_le_sub (ReferencePair.anti spin p x y hm.2) le_rfl),
      le_max_of_le_left ((sub_le_sub (ReferencePair.anti spin p x y hm.1) le_rfl).trans upper)⟩

/-- The two bounds of Lemma 3.1 for the zero-field expectation at any
fixed even side. One constant works for all meshes, all masses in the
compact set and all pairs of sites, including the diagonal. -/
theorem pair_lemma_compact {p : Parameters} {K : Set ℝ} (hK : IsCompact K)
    (spin : PairInequalities) (add : AddBonds)
    (dom : ∀ m ∈ K, GaussianDomination {p with mass := m})
    (small : ∀ m ∈ K, SmallCubes {p with mass := m})
    (dir : DirichletColumns) (bump : ChartMoments p) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ m ∈ K, ∀ x y : Torus n s,
      let G := ∫ φ, φ x * φ y ∂(periodic {p with mass := m, field := 0} n s).toMeasure
      |G - green n (lift x y)| ≤ C ∧ 0 ≤ G ∧ G ≤ C / (distance x y + mesh n) := by
  by_cases h : K.Nonempty
  · obtain ⟨lo,hlo,hmin⟩ := hK.exists_isLeast h
    obtain ⟨hi,hhi,hmax⟩ := hK.exists_isGreatest h
    obtain ⟨C,hC,hpair⟩ := pair_lemma_Icc (p := p) spin add (dom lo hlo) (small lo hlo)
      (dom hi hhi) (small hi hhi) dir bump s
    refine ⟨C,hC,?_⟩
    intro n m hm x y
    have ctrl := hpair n m ⟨hmin hm,hmax hm⟩
    have hd : 0 < distance x y + mesh n :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mesh_pos n)
    dsimp only
    rw [← base_eq {p with mass := m} x y]
    exact ⟨ctrl.difference x y,S_nn _ spin x y,(le_div_iff₀ hd).mpr (ctrl.bound x y)⟩
  · exact ⟨1,zero_lt_one,fun _ m hm => (h ⟨m,hm⟩).elim⟩

end Infrared

end QuarticField
end
