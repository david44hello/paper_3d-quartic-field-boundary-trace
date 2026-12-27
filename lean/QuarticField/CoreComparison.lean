-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CoverComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered LatticeGibbs.Quartic Real

variable {I : Type} [Fintype I]

/-- Keep the sites in `A` free and pin the extra core sites in `Out A`.
These pins follow the first marked set, so the same values occur in
`u,z` and in `v,w`. The remaining graph admits a small block comparison. -/
def CoreBlock (p : Parameters) (n R : ℕ) (J : I → I → ℝ) (B : ℝ) (u v w z : I → ℝ) : Prop :=
  ∃ A : I → Prop, right A u = right A z ∧ right A v = right A w ∧
    ∀ x ∈ rangeSet (Out A) (mesh n), ∀ y ∈ rangeSet (Out A) (mesh n),
      SmallBlock p n R (Jl A J) B (source A J u x) (source A J v y)
        (source A J w y) (source A J z x)

/-- Integrating the extra core spins preserves the cost of a single piece.
Only the block selected after pinning is subject to the size bound. -/
theorem CoreBlock.cut_bound {p : Parameters} {n R : ℕ} {J : I → I → ℝ} {c B : ℝ}
    {u v w z : I → ℝ} (block : CoreBlock p n R J B u v w z)
    (cost : ∀ (V : Type) [Fintype V] (W : Window n V), Cut.Cost (W.full p) (mesh n) c)
    (err : 2 * ((cube n R).card : ℝ) * exp (-c / Real.sqrt (mesh n)) ≤ 1/2)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n)
    (hu : Cut.FieldCap J u (mesh n)) (hv : Cut.FieldCap J v (mesh n))
    (hw : Cut.FieldCap J w (mesh n)) (hz : Cut.FieldCap J z (mesh n)) :
    let Z := fun f => cutZ J f (quad p n I) (quartic p n I) (mesh n)
    Z u * Z v ≤ 4 * exp B * (Z z * Z w) := by
  obtain ⟨A,huz,hvw,hA⟩ := block
  let r := quad p n I
  let l := quartic p n I
  let a := mesh n
  have hi (t) := decomposition A t r l a sym (qpos p n)
  change cutZ J u r l a * cutZ J v r l a ≤ 4 * exp B * (cutZ J z r l a * cutZ J w r l a)
  rw [(hi u).1, (hi v).1, (hi z).1, (hi w).1]
  refine integrate_pair (range_meas _ _) (hi u).2 (hi v).2 (hi z).2 (hi w).2 ?_
  intro x hx y hy
  obtain ⟨D,he,he',hs,hD⟩ := hA x hx y hy
  have hsmall : 2 * (Fintype.card (In D) : ℝ) * exp (-c / Real.sqrt (mesh n)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hs)
      (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le).trans err
  have hlocal : localZ A J u r l a x * localZ A J v r l a y ≤
      4 * exp B * (localZ A J w r l a y * localZ A J z r l a x) :=
    one_piece D p (exp_pos B).le cost (J := Jl A J)
      (fun i j => sym i.val j.val) (fun i j => nn i.val j.val) (row_sub A nn hd) hsmall
      (source_cap A nn hu hx) (source_cap A nn hv hy)
      (source_cap A nn hw hy) (source_cap A nn hz hx) he he' hD
  have e1 : outside A J u r l x = outside A J z r l x := by unfold outside; rw [huz]
  have e2 : outside A J v r l y = outside A J w r l y := by unfold outside; rw [hvw]
  have hpos : 0 ≤ outside A J z r l x * outside A J w r l y :=
    (mul_pos (weight_pos _ _ _ _ _) (weight_pos _ _ _ _ _)).le
  unfold fibre
  rw [e1,e2]
  change localZ A J u r l a x * _ * (localZ A J v r l a y * _) ≤
    4 * exp B * (localZ A J z r l a x * _ * (localZ A J w r l a y * _))
  rw [mul_mul_mul_comm, mul_mul_mul_comm (localZ A J z r l a x),
    mul_comm (localZ A J z r l a x) (localZ A J w r l a y), ← mul_assoc (4 * exp B)]
  exact mul_le_mul_of_nonneg_right hlocal hpos

/-- Change the marked pieces successively, integrating any extra core pins
separately for each change. -/
theorem from_core_blocks (p : Parameters) (spin : Inputs.SpinInequalities)
    (R d : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, ∀ (I T X Y : Type) [Fintype I] (J : I → I → ℝ)
      (h : (T → X) → Y → I → ℝ) (m q : ℕ) (part : T → Fin m),
      m ≤ d*q → (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) →
      (∀ i, ∑ j, J i j ≤ 6*mesh n) → (∀ x y, Cut.FieldCap J (h x y) (mesh n)) →
      (∀ i : Fin m, ∀ x x' : T → X, (∀ j, part j ≠ i → x j = x' j) →
      ∀ y y', CoreBlock p n R J B (h x y) (h x' y') (h x' y) (h x y')) →
      Cross (partitionMass p n J h) (exp ((d * (log 4+B))*q)) := by
  obtain ⟨c,hc,hcost⟩ := uniform_cost p spin
  have hlim := (cut_error_vanishes R hc).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hcost,hlim] with n hn he
  intro I T X Y _ J h m q part hm sym nn hd hcap hblock
  refine covered part (partition_positive p n J h)
    (add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hb) hm ?_
  intro i x x' hx y y'
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 4)]
  exact (hblock i x x' hx y y').cut_bound hn he.le sym nn hd
    (hcap _ _) (hcap _ _) (hcap _ _) (hcap _ _)

end Comparison

end QuarticField
end
