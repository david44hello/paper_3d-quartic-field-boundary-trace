-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Offset
public import QuarticField.PinDifferences
public import QuarticField.CoreComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered
variable {n s k : ℕ} {z : Site}

theorem offset_bond (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4)
    {i : Torus n s} (hi : ‖point n (offset z i)‖ ≤ 8*mesh k) (j : Torus n s) :
    interaction n adj i j = interaction n adj (offset z i) (offset z j) := by
  unfold interaction
  simp only [offset_adj_iff (j := j) hr hn hi]

/-- The two sums come from two successive restrictions. The only changes
seen from a free site lie on the designated side of the annulus. -/
theorem change_two {I T V : Type} [Fintype T] [Fintype V]
    (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4)
    (e : I → Torus n s) (he : ∀ i, ‖point n (offset z (e i))‖ < 8*mesh k)
    (P : Site → Prop) (a : T → Torus n s) (b : V → Torus n s)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    {x x' : T → ℝ} {y y' : V → ℝ}
    (hx : x ∈ rangeSet T (mesh n)) (hx' : x' ∈ rangeSet T (mesh n))
    (hy : y ∈ rangeSet V (mesh n)) (hy' : y' ∈ rangeSet V (mesh n))
    (px : ∀ i j, adj (e i) (a j) → x j ≠ x' j → P (offset z (a j)))
    (py : ∀ i j, adj (e i) (b j) → y j ≠ y' j → P (offset z (b j)))
    {d : I → ℝ} (hd : ∀ i,
      d i = (∑ j, interaction n adj (e i) (a j) * (x j - x' j)) +
        ∑ j, interaction n adj (e i) (b j) * (y j - y' j)) :
    Layer.Change n (fun i => offset z (e i)) P d := by
  refine Layer.combine _ P (offset z ∘ a) (offset z ∘ b)
    ((offset_injective z).comp ha) ((offset_injective z).comp hb)
    (fun i j h => hab i j (offset_injective z h)) _ _
    (Layer.delta_cap hx hx') (Layer.delta_cap hy hy') ?_ ?_ ?_
  · exact fun i j h hne => px i j ((offset_adj_iff hr hn (he i).le).mpr h) (sub_ne_zero.mp hne)
  · exact fun i j h hne => py i j ((offset_adj_iff hr hn (he i).le).mpr h) (sub_ne_zero.mp hne)
  · intro i
    rw [hd]
    simp only [offset_bond hr hn (he i).le,Function.comp_apply]

theorem away {A : Torus n s → Prop}
    (ha : ∀ u, dist (point n u) (point n z) ≤ 8*mesh k → A (Critical.wrap n s u))
    (j : Out A) : 8*mesh k < ‖point n (offset z j.val)‖ := by
  by_contra! h
  have hj := ha (offset z j.val + z) (by rwa [dist_offset_add])
  rw [wrap_offset_add] at hj
  exact j.property hj

theorem no_edge {i : Torus n s} (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (hi : ‖point n (offset z i)‖ ≤ mesh k)
    {j : Torus n s} (hj : 8*mesh k ≤ ‖point n (offset z j)‖) :
    interaction n adj i j = 0 :=
  ite_eq_right fun h => (offset_neighbor_lt hr hn hk hi h).not_ge hj

variable {A : Torus n s → Prop} {L : In A → Prop}

def outsideCore (L : In A → Prop) (k : ℕ) (z : Site) (i : In L) : Prop :=
  mesh k < ‖point n (offset z i.val.val)‖

def annulus (L : In A → Prop) (k : ℕ) (z : Site) (i : In (outsideCore L k z)) : Prop :=
  ‖point n (offset z i.val.val.val)‖ < 8 * mesh k

def markedSource (L : In A → Prop) (h : Torus n s → ℝ) (x : Out L → ℝ) (y : Out A → ℝ) :=
  source L (Jl A (interaction n adj)) (source A (interaction n adj) h y) x

def markedJ (L : In A → Prop) := Jl L (Jl A (interaction n adj))

theorem core_right (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (h : Torus n s → ℝ) (x : Out L → ℝ) (y y' : Out A → ℝ)
    (ha : ∀ j, y j ≠ y' j → 8*mesh k < ‖point n (offset z j.val)‖) :
    right (outsideCore L k z) (markedSource L h x y) =
      right (outsideCore L k z) (markedSource L h x y') := by
  funext i
  have hi := le_of_not_gt (show ¬ mesh k < ‖point n (offset z i.val.val.val)‖ from i.property)
  have eq (j : Out A) : interaction n adj i.val.val.val j.val * y j =
      interaction n adj i.val.val.val j.val * y' j := by
    by_cases hj : y j = y' j
    · rw [hj]
    rw [no_edge hr hn hk hi (ha j hj).le,zero_mul,zero_mul]
  simp only [right,markedSource,source,eq]

theorem outer_right (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (h : Torus n s → ℝ) {x x' : Out L → ℝ}
    (hx : ∀ j, x j ≠ x' j → ‖point n (offset z j.val.val)‖ ≤ mesh k)
    (y : Out A → ℝ) (u v : Out (outsideCore L k z) → ℝ) :
    right (annulus L k z) (source (outsideCore L k z) (markedJ L) (markedSource L h x y) u) =
    right (annulus L k z) (source (outsideCore L k z) (markedJ L) (markedSource L h x' y) v) := by
  funext i
  have hi : 8*mesh k ≤ ‖point n (offset z i.val.val.val.val)‖ := le_of_not_gt i.property
  have hu (j : Out (outsideCore L k z)) :
      interaction n adj i.val.val.val.val j.val.val.val = 0 := by
    rw [Cut.bonds_symm]
    exact no_edge hr hn hk (le_of_not_gt j.property) hi
  have ex (j : Out L) : interaction n adj i.val.val.val.val j.val.val * x j =
      interaction n adj i.val.val.val.val j.val.val * x' j := by
    by_cases he : x j = x' j
    · rw [he]
    rw [Cut.bonds_symm,no_edge hr hn hk (hx j he) hi,zero_mul,zero_mul]
  simp only [right,source,markedJ,markedSource,Jl,hu,ex,zero_mul]

end Comparison

end QuarticField
end
