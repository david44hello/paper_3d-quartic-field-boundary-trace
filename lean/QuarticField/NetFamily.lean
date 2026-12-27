-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceNet
public import QuarticField.SurfaceTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace NetRisk

/-- Insert a countable sequence of finite lists into a dense family. -/
theorem include_lists (S : Set Space) (d : ℕ → ℕ) (b : ∀ n, Fin (d n) → Test) :
    ∃ f : ℕ → Test, DenseOnSurface S f ∧
      ∀ n, ∃ j : Fin (d n) → ℕ, ∀ i, f (j i) = b n i := by
  obtain ⟨g,hg⟩ := Tests.dense S
  let U := range g ∪ ⋃ n, range (b n)
  have hc : U.Countable :=
    (countable_range g).union (countable_iUnion (fun n => countable_range (b n)))
  obtain ⟨f,he⟩ := hc.exists_eq_range ⟨g 0,Or.inl ⟨0,rfl⟩⟩
  refine ⟨f,?_,fun n => ?_⟩
  · intro φ
    obtain ⟨K,hK,hs,h⟩ := hg φ
    refine ⟨K,hK,hs,fun ε hε => ?_⟩
    obtain ⟨i,hi,hb⟩ := h ε hε
    have hm : g i ∈ U := Or.inl ⟨i,rfl⟩
    rw [he] at hm
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,by rw [hj]; exact hi,by rw [hj]; exact hb⟩
  · have hm (i) : b n i ∈ range f := by
      rw [← he]
      exact Or.inr (mem_iUnion.mpr ⟨n,⟨i,rfl⟩⟩)
    exact Classical.axiomOfChoice (fun i => (hm i : ∃ j, f j = b n i))

/-- One countable set of surface coordinates suffices for all interior
functions. Choosing the noise scale later does not change the trace. -/
theorem net_family (D : Domain) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℝ) (f : ℕ → Test), 0 < c ∧ DenseOnSurface (frontier D.val) f ∧
      ∀ M : ℝ, ∃ k : ℝ, 0 < k ∧ M ≤ k ∧
        ∃ N : SurfaceNet (frontier D.val) (η / (20*k)) c,
          ∃ j : Fin N.d → ℕ, ∀ i, f (j i) = N.b i := by
  obtain ⟨c,δ,hc,hδ,hnet⟩ := SurfaceNet.frontier_nets D.property
  let k := fun l : ℕ => max (l:ℝ) (η/(20*δ))
  have hk (l) : 0 < k l := lt_of_lt_of_le (by positivity : (0:ℝ) < η/(20*δ)) (le_max_right _ _)
  have hr (l) : η/(20*k l) ≤ δ := by
    have h := (div_le_iff₀ (by positivity : 0 < 20*δ)).mp
      (show η/(20*δ) ≤ k l from le_max_right _ _)
    exact (div_le_iff₀ (mul_pos (by norm_num) (hk l))).mpr (by linarith)
  let N := fun l => Classical.choice
    (hnet (η/(20*k l)) (div_pos hη (mul_pos (by norm_num) (hk l))) (hr l))
  obtain ⟨f,hf,h⟩ := include_lists (frontier D.val) (fun l => (N l).d) (fun l => (N l).b)
  refine ⟨c,f,hc,hf,fun M => ?_⟩
  obtain ⟨l,hl⟩ := exists_nat_gt M
  exact ⟨k l,hk l,hl.le.trans (le_max_left _ _),N l,h l⟩

end NetRisk

end QuarticField
end
