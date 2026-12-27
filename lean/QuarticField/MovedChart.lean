-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Offset
public import QuarticField.Recentering

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace MovedChart
open Critical BlockChart Split Comparison

variable {n s : ℕ} {B : Finset Site} {z : Site}

/-- A block fits about a lattice centre when every site and its nearest
neighbours have unique representatives in the translated chart. -/
def Fits (n s : ℕ) (B : Finset Site) (z : Site) :=
  ∀ x ∈ B, 2 * (Geometry.radius (x-z) + 1) < period n s

theorem charts {U : Set Space} (hs : Encloses U s) :
    ∀ᶠ n in atTop, ∀ B : Finset Site, (∀ x ∈ B, point n x ∈ U) → ∃ z, Fits n s B z := by
  obtain ⟨z,r,K,_,hk,h⟩ := Recenter.chart hs
  filter_upwards [h] with n hn
  intro B hb
  obtain ⟨Q,hQ⟩ := Recenter.sites n (Metric.isBounded_ball (x := (0:Space)) (r := r))
  refine ⟨Recenter.offset n z,fun i hi => Recenter.fits hn.1 hQ _ ?_⟩
  exact (hQ _).mpr (hk (subset_closure (hn.2 i (hb i hi))))

def lift (z : Site) (i : Torus n s) : Site := offset z i + z

theorem back (z : Site) (i : Torus n s) : wrap n s (lift z i) = i :=
  wrap_offset_add z i

theorem lift_wrap {x : Site} (hx : 2 * Geometry.radius (x-z) < period n s) :
    lift z (wrap n s x) = x := by
  have he : wrap n s x - wrap n s z = wrap n s (x-z) := by ext; simp [wrap]
  rw [lift,offset,he,TorusChart.unwrapped hx,sub_add_cancel]

theorem free (hf : Fits n s B z) (i : ↥B) : lift z (wrap n s i.val) = i.val :=
  lift_wrap (by have := hf _ i.property; omega)

theorem outside (hf : Fits n s B z) (j : ↥(exteriorSites B)) :
    lift z (wrap n s j.val) = j.val := by
  obtain ⟨i,hi,ha⟩ := TorusChart.exterior_neighbor j.property
  have he : adj (i-z) (j.val-z) := (Shifted.adjacent (d := z)).mpr (by simpa using ha)
  exact lift_wrap (by have := radius_neighbor he; have := hf i hi; omega)

def inside (B : Finset Site) (z : Site) (i : Torus n s) := lift z i ∈ B

def sites (hf : Fits n s B z) : ↥B ≃ In (inside (n := n) (s := s) B z) where
  toFun i := ⟨wrap n s i.val,by rw [inside,free hf i]; exact i.property⟩
  invFun j := ⟨lift z j.val,j.property⟩
  left_inv i := Subtype.ext (free hf i)
  right_inv j := Subtype.ext (back z j.val)

def layer (hf : Fits n s B z) (j : ↥(exteriorSites B)) : Out (inside (n := n) (s := s) B z) :=
  ⟨wrap n s j.val,by rw [inside,outside hf j]; exact (Finset.mem_sdiff.mp j.property).2⟩

theorem injective (hf : Fits n s B z) : Function.Injective (layer hf) := by
  intro i j hij
  exact Subtype.ext ((outside hf i).symm.trans
    ((congrArg (fun k => lift z k.val) hij).trans (outside hf j)))

theorem bond (hf : Fits n s B z) (i : ↥B) (j : Torus n s) :
    interaction n adj (wrap n s i.val) j = interaction n adj i.val (lift z j) := by
  have ha : adj (wrap n s i.val) j ↔ adj i.val (lift z j) := by
    refine ⟨fun h => ?_,fun h => by simpa only [back] using TorusChart.edge (n := n) (s := s) h⟩
    have he : adj (wrap n s (i.val-z)) (j - wrap n s z) := by
      rw [show wrap n s (i.val-z) = wrap n s i.val - wrap n s z by ext; simp [wrap],
        sub_eq_add_neg,sub_eq_add_neg,add_comm (wrap n s i.val),add_comm j,
        PeriodicMass.neighbor_add]
      exact h
    have h' := TorusChart.lift_edge (hf _ i.property) he
    simpa only [sub_add_cancel,lift,offset] using (Shifted.adjacent (d := z)).mp h'
  simp only [interaction,ha]

theorem incoming (hf : Fits n s B z) (p : Parameters)
    (y : Out (inside (n := n) (s := s) B z) → ℝ) (i : ↥B) :
    Split.source (inside B z) (interaction n adj) (Laplace.constant n s p.field) y (sites hf i) =
      PinOrder.source p n B (fun j => y (layer hf j)) i := by
  unfold Split.source PinOrder.source Laplace.constant
  congr 1
  symm
  change _ = ∑ j, interaction n adj (wrap n s i.val) j.val * y j
  refine Fintype.sum_of_injective _ (injective hf) _ _ ?_ ?_
  · intro j hj
    rw [bond hf]
    refine mul_eq_zero.mpr (.inl (ite_eq_right fun h => ?_))
    exact hj ⟨⟨_,Shifted.boundary i.property j.property h⟩,Subtype.ext (back z j.val)⟩
  · intro j
    change _ = interaction n adj (wrap n s i.val) (wrap n s j.val) * y (layer hf j)
    rw [bond hf,outside hf j]

def chart (hf : Fits n s B z) (p : Parameters) :
    Chart p n B (interaction n adj) (Laplace.constant n s p.field) where
  A := inside B z
  e := sites hf
  pin y j := y (layer hf j)
  good y hy j := by simpa only [one_div] using hy (layer hf j) (Finset.mem_univ _)
  bonds i j := by
    change interaction n adj (wrap n s i.val) (wrap n s j.val) = _
    rw [bond hf,free hf j]
    rfl
  fields := incoming hf p

end MovedChart

end QuarticField
end
