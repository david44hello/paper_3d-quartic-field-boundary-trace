-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Concentration

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace TorusChart
open Critical BlockChart Split
variable {n s : ℕ} {B : Finset Site}

/-- Enough room to include all nearest neighbors with unique lifts. -/
def Fits (n s : ℕ) (B : Finset Site) : Prop :=
  ∀ i ∈ B, 2 * (Geometry.radius i + 1) < period n s

def inside (B : Finset Site) (i : Torus n s) := coord i ∈ B

theorem unwrapped {i : Site} (h : 2 * Geometry.radius i < period n s) :
    coord (wrap n s i) = i := unroll (fun _ => rfl) h

theorem edge {x y : Site} (h : adj x y) : adj (wrap n s x) (wrap n s y) := by
  obtain ⟨i,hi,ho⟩ := h
  exact ⟨i, by rcases hi with he|he <;> simp [wrap,he], fun j hj => by simp [wrap,ho j hj]⟩

theorem lift_edge {i : Site} (hi : 2 * (Geometry.radius i + 1) < period n s)
    {j : Torus n s} (hj : adj (wrap n s i) j) : adj i (coord j) := by
  obtain ⟨k,hk,hr⟩ := hj
  obtain ⟨a,ha,h⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ j k = wrap n s i k + (a : ZMod _) := by
    rcases hk with hk|hk
    · exact ⟨1,.inl rfl,by simpa using hk⟩
    · exact ⟨-1,.inr rfl,by simpa [sub_eq_add_neg] using hk⟩
  let y := Function.update i k (i k + a)
  have hy : adj i y := by
    refine ⟨k, ?_, fun m hm => by simp [y,hm]⟩
    rcases ha with ha|ha <;> simp [y,ha,sub_eq_add_neg]
  have he : coord j = y := by
    apply unroll _ (by have := radius_neighbor hy; omega)
    intro m
    by_cases hm : m = k
    · subst m; simp [y,h,wrap]
    · simp [y,hm,hr m hm,wrap]
  rwa [he]

theorem exterior_neighbor {j : Site} (hj : j ∈ exteriorSites B) :
    ∃ i ∈ B, adj i j := by
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hj).1
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
  refine ⟨i,hi,k,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl <;> simp [shift,sub_eq_add_neg]

variable (hf : Fits n s B)

theorem Fits.free (hf : Fits n s B) (i : ↥B) : coord (wrap n s i.val) = i.val :=
  unwrapped (by have := hf _ i.property; omega)

theorem Fits.layer (hf : Fits n s B) (j : ↥(exteriorSites B)) :
    coord (wrap n s j.val) = j.val := by
  obtain ⟨i,hi,hj⟩ := exterior_neighbor j.property
  exact unwrapped (by have := hf i hi; have := radius_neighbor hj; omega)

def sites (hf : Fits n s B) : ↥B ≃ In (inside (n := n) (s := s) B) where
  toFun i := ⟨wrap n s i.val, by rw [inside,hf.free i]; exact i.property⟩
  invFun j := ⟨coord j.val,j.property⟩
  left_inv i := Subtype.ext (hf.free i)
  right_inv j := Subtype.ext (wrap_coord j.val)

def layer (hf : Fits n s B) (j : ↥(exteriorSites B)) : Out (inside (n := n) (s := s) B) :=
  ⟨wrap n s j.val,by rw [inside,hf.layer j]; exact (Finset.mem_sdiff.mp j.property).2⟩

theorem injective : Function.Injective (layer hf) := by
  intro i j hij
  exact Subtype.ext ((hf.layer i).symm.trans
    ((congrArg (fun k => coord k.val) hij).trans (hf.layer j)))

theorem bond (i : ↥B) (j : Torus n s) (hf : Fits n s B) :
    interaction n adj (wrap n s i.val) j = interaction n adj i.val (coord j) := by
  have h : adj (wrap n s i.val) j ↔ adj i.val (coord j) :=
    ⟨lift_edge (hf _ i.property),fun he => by simpa only [wrap_coord] using edge (n := n) (s := s) he⟩
  simp only [interaction,h]

theorem vanishes (i : ↥B) (j : Out (inside (n := n) (s := s) B))
    (hj : j ∉ Set.range (layer hf)) :
    interaction n adj (wrap n s i.val) j.val = 0 := by
  rw [bond i j.val hf]
  exact ite_eq_right fun ha => hj ⟨⟨_,Shifted.boundary i.property j.property ha⟩,
    Subtype.ext (wrap_coord j.val)⟩

theorem incoming (p : Parameters) (y : Out (inside (n := n) (s := s) B) → ℝ) (i : ↥B) :
    Split.source (inside B) (interaction n adj) (Laplace.constant n s p.field) y (sites hf i) =
      PinOrder.source p n B (fun j => y (layer hf j)) i := by
  unfold Split.source PinOrder.source Laplace.constant
  congr 1
  symm
  change _ = ∑ j, interaction n adj (wrap n s i.val) j.val * y j
  refine Fintype.sum_of_injective _ (injective hf) _ _ ?_ ?_
  · intro j hj
    rw [vanishes hf i j hj,zero_mul]
  · intro j
    change _ = interaction n adj (wrap n s i.val) (wrap n s j.val) * y (layer hf j)
    rw [bond i _ hf,hf.layer j]

def chart (hf : Fits n s B) (p : Parameters) :
    Chart p n B (interaction n adj) (Laplace.constant n s p.field) where
  A := inside B
  e := sites hf
  pin y j := y (layer hf j)
  good y hy j := by simpa only [one_div] using hy (layer hf j) (Finset.mem_univ _)
  bonds i j := by
    change interaction n adj (wrap n s i.val) (wrap n s j.val) = _
    rw [bond i _ hf,hf.free j]
    rfl
  fields := incoming hf p

end TorusChart

end QuarticField
end
