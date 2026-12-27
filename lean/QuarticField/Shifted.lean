-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BlockChart

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Shifted
open Split BlockChart
variable {B D : Finset Site} {d : Site}

theorem adjacent {x y : Site} : adj x y ↔ adj (x+d) (y+d) := by
  unfold adj
  simp only [Pi.add_apply]
  refine exists_congr fun i => and_congr ?_ ?_
  · omega
  · simp

theorem boundary {x y : Site} (hx : x ∈ B) (hy : y ∉ B) (ha : adj x y) :
    y ∈ exteriorSites B := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,?_⟩,hy⟩
  obtain ⟨i,hi,h⟩ := ha
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hi|hi
  · left
    ext j
    by_cases hj : j = i
    · subst j; simp [shift,hi]
    · simp [shift,hj,h _ hj]
  · right
    ext j
    by_cases hj : j = i
    · subst j; simp [shift,hi,sub_eq_add_neg]
    · simp [shift,hj,h _ hj]

/-- The translated free set and all of its neighbors are free in D. -/
structure Room (B D : Finset Site) (d : Site) : Prop where
  free : ∀ i ∈ B, i + d ∈ D
  layer : ∀ j ∈ exteriorSites B, j + d ∈ D

def inside (B : Finset Site) (d : Site) (i : ↥D) := i.val - d ∈ B

variable (r : Room B D d)
include r in
theorem all_neighbors (i : ↥B) (v : Site) (ha : adj (i.val + d) v) : v ∈ D := by
  have hadj : adj i.val (v-d) := (adjacent (d := d)).mpr (by rwa [sub_add_cancel])
  by_cases hv : v-d ∈ B
  · simpa using r.free _ hv
  · simpa using r.layer _ (boundary i.property hv hadj)

def sites (r : Room B D d) : ↥B ≃ In (inside (D := D) B d) where
  toFun i := ⟨⟨i.val+d,r.free _ i.property⟩,by simp [inside]⟩
  invFun j := ⟨j.val.val - d,j.property⟩
  left_inv i := Subtype.ext (add_sub_cancel_right i.val d)
  right_inv j := Subtype.ext (Subtype.ext (sub_add_cancel j.val.val d))

def layer (r : Room B D d) (j : ↥(exteriorSites B)) : Out (inside (D := D) B d) :=
  ⟨⟨j.val+d,r.layer _ j.property⟩,by simpa [inside] using (Finset.mem_sdiff.mp j.property).2⟩

theorem injective : Function.Injective (layer r) := by
  intro i j he
  exact Subtype.ext (add_right_cancel (congrArg (fun k => k.val.val) he))

theorem bond (n : ℕ) (x y d : Site) :
    interaction n adj (x+d) (y+d) = interaction n adj x y := by
  unfold interaction
  rw [← adjacent]

theorem vanishes (n : ℕ) (i : ↥B)
    (j : Out (inside (D := D) B d)) (hj : j ∉ Set.range (layer r)) :
    Cut.freeBonds n D (sites r i).val j.val = 0 := by
  have ha : ¬adj (i.val+d) j.val.val := by
    intro hh
    have he : adj i.val (j.val.val-d) := (adjacent (d := d)).mpr (by rwa [sub_add_cancel])
    exact hj ⟨⟨_,boundary i.property j.property he⟩,
      Subtype.ext (Subtype.ext (sub_add_cancel j.val.val d))⟩
  exact ite_eq_right ha

theorem incoming (p : Parameters) (n : ℕ) (η : Pins D)
    (y : Out (inside (D := D) B d) → ℝ) (i : ↥B) :
    Split.source (inside B d) (Cut.freeBonds n D) (PinOrder.source p n D η) y (sites r i) =
      PinOrder.source p n B (fun j => y (layer r j)) i := by
  have none (j : ↥(exteriorSites D)) :
      interaction n adj (sites r i).val.val j.val * η j = 0 := by
    have ha : ¬adj (i.val+d) j.val := fun h =>
      (Finset.mem_sdiff.mp j.property).2 (all_neighbors r i j.val h)
    exact mul_eq_zero.mpr (.inl (ite_eq_right ha))
  unfold Split.source PinOrder.source
  rw [Finset.sum_eq_zero (fun j _ => none j), add_zero]
  congr 1
  symm
  exact Fintype.sum_of_injective (layer r) (injective r) _ _
    (fun j hj => by rw [vanishes r n i j hj,zero_mul])
    (fun j => congrArg (· * y (layer r j)) (bond n i.val j.val d).symm)

def chart (r : Room B D d) (p : Parameters) (n : ℕ) (η : Pins D) :
    Chart p n B (Cut.freeBonds n D) (PinOrder.source p n D η) where
  A := inside B d
  e := sites r
  pin y j := y (layer r j)
  good y hy j := by simpa only [one_div] using hy (layer r j) (Finset.mem_univ _)
  bonds i j := bond n i.val j.val d
  fields := incoming r p n η

end Shifted

end QuarticField
end
