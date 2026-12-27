-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LayerBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Layer
open Comparison

variable {n : ℕ} {I T V : Type} [Fintype T] [Fintype V]

/-- Variation between two admissible sets of pins, including endpoints. -/
theorem delta_cap {x y : T → ℝ} (hx : x ∈ rangeSet T (mesh n)) (hy : y ∈ rangeSet T (mesh n))
    (j : T) : |x j - y j| ≤ 2 / mesh n := by
  exact (abs_sub _ _).trans ((add_le_add (hx j (Finset.mem_univ _))
    (hy j (Finset.mem_univ _))).trans_eq (by ring))

/-- Joining two disjoint lists of pins describes the difference of the
sources after two successive restrictions. -/
theorem combine (e : I → Site) (P : Site → Prop)
    (a : T → Site) (b : V → Site)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (x : T → ℝ) (y : V → ℝ) (hx : ∀ j, |x j| ≤ 2 / mesh n) (hy : ∀ j, |y j| ≤ 2 / mesh n)
    (px : ∀ i j, adj (e i) (a j) → x j ≠ 0 → P (a j))
    (py : ∀ i j, adj (e i) (b j) → y j ≠ 0 → P (b j))
    {d : I → ℝ} (hd : ∀ i, d i = (∑ j, interaction n adj (e i) (a j) * x j) +
        ∑ j, interaction n adj (e i) (b j) * y j) :
    Change n e P d := by
  refine ⟨T ⊕ V, inferInstance, Sum.elim a b, Sum.elim x y, ?_, ?_, ?_, ?_⟩
  · intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (ha he)
      | inr j => exact (hab i j he).elim
    | inr i =>
      cases j with
      | inl j => exact (hab j i he.symm).elim
      | inr j => exact congrArg Sum.inr (hb he)
  · rintro (j|j)
    · exact hx j
    · exact hy j
  · rintro i (j|j)
    · exact px i j
    · exact py i j
  · intro i
    rw [Fintype.sum_sum_type]
    exact hd i

end Layer

end QuarticField
end
