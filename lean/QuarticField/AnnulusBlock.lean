-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Annulus

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered
variable {n s k : ℕ} {z : Site} {p : Parameters} {B : ℝ}
variable {A : Torus n s → Prop} {L : In A → Prop}

/-- All sites still integrated after the outer spins and the extra core
spins are fixed. -/
def liftSite (L : In A → Prop) (k : ℕ) (z : Site) (i : In (annulus L k z)) : Torus n s :=
  i.val.val.val.val

theorem lift_injective : Function.Injective (liftSite L k z) :=
  fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))

theorem lift_free (hr : 8*mesh k ≤ 1/4) (i : In (annulus L k z)) :
    offset z (liftSite L k z i) ∈ Layer.free n (mesh k) := by
  have hi : ‖point n (offset z (liftSite L k z i))‖ < 8*mesh k := i.property
  exact Finset.mem_filter.mpr ⟨(mem_cube (by decide : 0 < 1) _).mpr (by
    norm_num; linarith),i.val.property,hi⟩

theorem lift_card (hr : 8*mesh k ≤ 1/4) :
    Fintype.card (In (annulus L k z)) ≤ (cube n 1).card := by
  let f : In (annulus L k z) → ↥(cube n 1) := fun i =>
    ⟨_, (Finset.mem_filter.mp (lift_free hr i)).1⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f (fun _ _ h =>
    lift_injective (offset_injective z (congrArg Subtype.val h)))

def annulusSource (L : In A → Prop) (k : ℕ) (z : Site)
    (h : Torus n s → ℝ) (x : Out L → ℝ) (y : Out A → ℝ)
    (a : Out (outsideCore L k z) → ℝ) (b : Out (annulus L k z) → ℝ) :=
  source (annulus L k z) (Jl (outsideCore L k z) (markedJ L))
    (source (outsideCore L k z) (markedJ L) (markedSource L h x y) a) b

/-- Comparison for a single marked piece, allowing other marked sites
and arbitrary fixed fields on the unmarked sites. -/
theorem annulus_block (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (four : Layer.Four p k n B)
    (h : Torus n s → ℝ) {x x' : Out L → ℝ} {y y' : Out A → ℝ}
    (ha : ∀ j, y j ≠ y' j → 8*mesh k < ‖point n (offset z j.val)‖)
    (hx : x ∈ rangeSet (Out L) (mesh n)) (hx' : x' ∈ rangeSet (Out L) (mesh n))
    (hy : y ∈ rangeSet (Out A) (mesh n)) (hy' : y' ∈ rangeSet (Out A) (mesh n))
    (hd : ∀ j, x j ≠ x' j → ‖point n (offset z j.val.val)‖ ≤ mesh k) :
    CoreBlock p n 1 (markedJ L) B (markedSource L h x y) (markedSource L h x' y')
      (markedSource L h x' y) (markedSource L h x y') := by
  refine ⟨outsideCore L k z,core_right hr hn hk h x y y' ha,
    core_right hr hn hk h x' y' y (fun j hj => ha j (Ne.symm hj)),?_⟩
  intro a ha₁ a' ha₂
  refine ⟨annulus L k z,outer_right hr hn hk h hd y a a',
    outer_right hr hn hk h (fun j hj => hd j (Ne.symm hj)) y' a' a,lift_card hr,?_⟩
  intro b hb b' hb'
  let e := liftSite L k z
  let J := Jl (annulus L k z) (Jl (outsideCore L k z) (markedJ L))
  let src := annulusSource L k z h
  have he (i : In (annulus L k z)) : ‖point n (offset z (e i))‖ < 8*mesh k := i.property
  refine four _ (fun i => offset z (e i)) J ((offset_injective z).comp lift_injective)
    (lift_free hr) (fun i j => offset_bond hr hn (he i).le (e j))
    (src x y a b) (src x' y' a' b') (src x' y a' b) (src x y' a b') ?_ ?_ ?_
  · funext i
    simp only [src,annulusSource,markedSource,source,Pi.sub_apply]
    ring
  · refine change_two hr hn e he (fun u => ‖point n u‖ ≤ mesh k)
      (fun j : Out L => j.val.val)
      (fun j : Out (outsideCore L k z) => j.val.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))) ?_
      hx hx' ha₁ ha₂ (fun _ j _ => hd j) (fun _ j _ _ => le_of_not_gt j.property) ?_
    · intro i j hij
      have eq : i.val = j.val.val := Subtype.ext hij
      exact i.property (eq.symm ▸ j.val.property)
    · intro i
      simp only [Pi.sub_apply,src,annulusSource,markedSource,source,markedJ,Jl,
        mul_sub,Finset.sum_sub_distrib,e,liftSite]
      ring
  · refine change_two hr hn e he (fun u => ‖point n u‖ = 8*mesh k)
      (fun j : Out A => j.val)
      (fun j : Out (annulus L k z) => j.val.val.val.val)
      (fun _ _ h => Subtype.ext h)
      (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))) ?_
      hy hy' hb hb' ?_ ?_ ?_
    · intro i j hij
      exact i.property (hij.symm ▸ j.val.val.val.property)
    · intro i j hij hj
      exact ((ha j hj).not_ge (offset_neighbor_le hr hn hk (he i) hij)).elim
    · intro i j hij _
      exact le_antisymm (offset_neighbor_le hr hn hk (he i) hij) (le_of_not_gt j.property)
    · intro i
      simp only [Pi.sub_apply,src,annulusSource,markedSource,source,markedJ,Jl,
        mul_sub,Finset.sum_sub_distrib,e,liftSite]
      ring

end Comparison

end QuarticField
end
