-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.AnnulusBlock
public import QuarticField.MarkedMarginal
public import QuarticField.PieceCover

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered

variable {n s k : ℕ} {p : Parameters} {A : Torus n s → Prop}

/-- A site-dependent physical field up to a⁻² obeys the cap in counting
coordinates. This includes the constant fields for fine enough meshes. -/
theorem torus_cap {g : Torus n s → ℝ} (hp : ∀ i, |g i| ≤ (mesh n^2)⁻¹) :
    Cut.FieldCap (interaction n adj) (fun i => mesh n^3 * g i) (mesh n) := by
  intro i
  have ha := mesh_pos n
  have hd := Cut.bonds_le n i Finset.univ
  have hr := (div_le_iff₀ ha).mpr hd
  rw [abs_mul,abs_of_pos (pow_pos ha _)]
  exact (mul_le_mul_of_nonneg_left (hp i) (pow_pos ha _).le).trans
    ((show mesh n^3 * (mesh n^2)⁻¹ = mesh n by field_simp).trans_le
      (le_add_of_nonneg_right (sub_nonneg.mpr hr)))

abbrev Pin (n : ℕ) := ↥(Icc (-(1/mesh n)) (1/mesh n))
def values {T : Type} (x : T → Pin n) : T → ℝ := fun j => (x j).val
theorem values_mem {T : Type} [Fintype T] (x : T → Pin n) :
    values x ∈ rangeSet T (mesh n) := fun j _ => abs_le.mpr (x j).property

theorem values_of_mem {T : Type} [Fintype T] {x : T → ℝ} (hx : x ∈ rangeSet T (mesh n)) :
    ∃ u : T → Pin n, values u = x :=
  ⟨fun j => ⟨x j,abs_le.mp (hx j (Finset.mem_univ _))⟩,rfl⟩

def markedZ (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) (y : Out A → ℝ) :=
  cutZ (markedJ L) (markedSource L h x y) (quad p n _) (quartic p n _) (mesh n)

/-- The exterior pair need agree only in the small cubes, so fixed pins
are allowed throughout. The covering count q enters the exponent once. -/
def PartitionBound (p : Parameters) (n k d : ℕ) (B : ℝ) : Prop :=
  ∀ s (A : Torus n s → Prop) (L : In A → Prop) (h : Torus n s → ℝ),
    Cut.FieldCap (interaction n adj) h (mesh n) →
    ∀ (m q : ℕ) (part : Out L → Fin m) (z : Fin m → Site), m ≤ d*q →
    (∀ i, ‖point n (offset (z (part i)) i.val.val)‖ ≤ mesh k) →
    ∀ x ∈ rangeSet (Out L) (mesh n), ∀ x' ∈ rangeSet (Out L) (mesh n),
    ∀ y ∈ rangeSet (Out A) (mesh n), ∀ y' ∈ rangeSet (Out A) (mesh n),
    (∀ i j, y j ≠ y' j → 8*mesh k < ‖point n (offset (z i) j.val)‖) →
    let Z := markedZ p L h
    Z x y * Z x' y' ≤ Real.exp ((d*(Real.log 4+B))*q) * (Z x y' * Z x' y)

theorem partition_bound (spin : Inputs.SpinInequalities) (hr : 8*mesh k ≤ 1/4)
    {B : ℝ} (hb : 0 ≤ B) (four : ∀ᶠ n in atTop, Layer.Four p k n B) (d : ℕ) :
    ∀ᶠ n in atTop, PartitionBound p n k d B := by
  filter_upwards [from_core_blocks p spin 1 d hb, four, eventually_ge_atTop k,
    Cut.mesh_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hh hf hk hn
  intro s A L h cap m q part z hm hi x hx x' hx' y hy y' hy' ho
  obtain ⟨u,rfl⟩ := values_of_mem hx
  obtain ⟨v,rfl⟩ := values_of_mem hx'
  let Y : Bool → Out A → ℝ := fun b => if b then y else y'
  have hY (b : Bool) : Y b ∈ rangeSet (Out A) (mesh n) := by
    cases b
    · exact hy'
    · exact hy
  have hsep (b c : Bool) (i : Fin m) (j : Out A) (hj : Y b j ≠ Y c j) :
      8*mesh k < ‖point n (offset (z i) j.val)‖ := by
    apply ho i j
    intro e
    apply hj
    cases b <;> cases c <;> simp [Y,e]
  let H := fun (a : Out L → Pin n) (b : Bool) => markedSource L h (values a) (Y b)
  have hnn (i j : In A) : 0 ≤ Jl A (interaction n adj) i j := Cut.bonds_nonneg _ _ _
  have hd (i : Torus n s) := Cut.bonds_le n i Finset.univ
  have hcap (a b) : Cut.FieldCap (markedJ L) (H a b) (mesh n) :=
    source_cap L hnn (source_cap A (Cut.bonds_nonneg _) cap (hY b)) (values_mem a)
  have cross : Cross (partitionMass p n (markedJ L) H) (Real.exp ((d*(Real.log 4+B))*q)) := by
    refine hh _ _ _ _ _ _ m q part hm (fun i j => Cut.bonds_symm n i.val.val j.val.val)
      (fun i j => hnn i.val j.val) (row_sub L hnn (row_sub A (Cut.bonds_nonneg _) hd))
      hcap ?_
    intro i a a' same b c
    refine annulus_block hr hn.le hk hf h (hsep b c i) (values_mem a) (values_mem a')
      (hY b) (hY c) ?_
    intro j hne
    have eq : part j = i := by
      by_contra ne
      exact hne (congrArg Subtype.val (same j ne))
    rw [← eq]
    exact hi j
  exact cross u v true false

end Comparison

end QuarticField
end
