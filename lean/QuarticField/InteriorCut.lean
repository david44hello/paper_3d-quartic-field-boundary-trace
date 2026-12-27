-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PartitionCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open LatticeGibbs.Quartic Split Buffered

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable {J : I → I → ℝ} {h : I → ℝ} {a : ℝ} {n : ℕ}

theorem row_decompose (J : I → I → ℝ) (i : In A) :
    (∑ j, J i.val j) = (∑ j, Jl A J i j) + ∑ j : Out A, J i.val j.val :=
  (Fintype.sum_subtype_add_sum_subtype A (J i.val)).symm

theorem source_cap (nn : ∀ i j, 0 ≤ J i j)
    (cap : Cut.FieldCap J h a) {y : Out A → ℝ} (hy : y ∈ rangeSet (Out A) a) :
    Cut.FieldCap (Jl A J) (source A J h y) a := by
  intro i
  refine (abs_add_le _ _).trans ((add_le_add (cap i.val)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  have he : ∑ j : Out A, |J i.val j.val * y j| ≤ (∑ j : Out A, J i.val j.val) / a := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (nn _ _)]
    exact (mul_le_mul_of_nonneg_left (hy j (Finset.mem_univ _)) (nn _ _)).trans_eq (by ring)
  rw [row_decompose A J i, add_div]
  linarith only [he]

theorem row_sub (nn : ∀ i j, 0 ≤ J i j) (hd : ∀ i, ∑ j, J i j ≤ 6*a) (i : In A) :
    (∑ j, Jl A J i j) ≤ 6*a := by
  have hh := hd i.val
  rw [row_decompose A J i] at hh
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nn _ _)).trans hh

def insideZ (J : I → I → ℝ) (h r l : I → ℝ) (y : Out A → ℝ) :=
  partitionFn (Jl A J) (source A J h y) (left A r) (left A l)

def localZ (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) (y : Out A → ℝ) :=
  cutZ (Jl A J) (source A J h y) (left A r) (left A l) a

theorem inside_compare (p : Parameters) {c : ℝ}
    (cost : ∀ (V : Type) [Fintype V] (W : Window n V), Cut.Cost (W.full p) (mesh n) c)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n) (cap : Cut.FieldCap J h (mesh n))
    (hs : 2 * (Fintype.card (In A) : ℝ) * Real.exp (-c / Real.sqrt (mesh n)) ≤ 1/2)
    {y : Out A → ℝ} (hy : y ∈ rangeSet (Out A) (mesh n)) :
    let Z := insideZ A J h (quad p n I) (quartic p n I) y
    let Z' := localZ A J h (quad p n I) (quartic p n I) (mesh n) y
    1/2 * Z ≤ Z' ∧ Z' ≤ Z := by
  let W : Window n (In A) := enclose (Jl A J) (source A J h y) Finset.univ
    (fun i j => sym i.val j.val) (fun i j => nn i.val j.val)
    (row_sub A nn hd) (source_cap A nn cap hy)
  exact transfer_cut (J := Jl A J) (h := source A J h y) (r := left A (quad p n I))
    (l := left A (quartic p n I)) (fun i => qpos _ _ i.val) (cost _ W) hs

end Comparison

end QuarticField
end
