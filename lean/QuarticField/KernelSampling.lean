-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.KernelUniform
public import QuarticField.Periodize
public import QuarticField.HeatLimit
public import QuarticField.HeatEstimate
public import QuarticField.GreenIntegral
public import QuarticField.SampleSmooth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Infrared SharpEnergy
variable {K : Set Space} {s n : ℕ}

theorem integrated (h : LineEstimate) : Integrated :=
  ⟨green_integral,kernel_integrable,h.integral_bound,h.fifth,fun _ ht _ hs _ _ hi =>
    line_limit ht hs hi⟩

def discrete (n s : ℕ) (z : Space × Space) : ℝ :=
  lattice n s (Recenter.offset n z.1 - Recenter.offset n z.2)

def continuousKernel (s : ℕ) (z : Space × Space) : ℝ := periodized s (z.1 - z.2)

theorem offset_point (n : ℕ) (z : Site) : Recenter.offset n (point n z) = z := by
  funext i
  rw [Recenter.offset,point,mul_div_cancel_left₀ _ (mesh_pos n).ne',Int.floor_intCast]

theorem offset_grid {x : Space} (hx : x ∈ grid s K n) :
    point n (Recenter.offset n x) = x := by
  obtain ⟨i,rfl⟩ := hx.2
  rw [position,offset_point]

theorem agrees (n s : ℕ) (i j : Torus n s) :
    discrete n s (position n s i,position n s j) = freePair n s i j := by
  have he := periodize n s (Critical.coord i) (Critical.coord j)
  rw [Critical.wrap_coord,Critical.wrap_coord] at he
  simp only [discrete,position,offset_point]
  exact he.symm

theorem compact_kernel (h : LineEstimate) (s : ℕ)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s:ℝ)/2) :
    ∃ C : ℝ, 0 ≤ C ∧ Kernels atTop K (grid s K) mesh C (fun n => discrete n s)
      (continuousKernel s) := by
  obtain ⟨C,hC,hb⟩ := lattice_bound (integrated h) copies s
  refine ⟨C,hC,Eventually.of_forall fun n => (mesh_pos n).le,Cut.mesh_small,
    Eventually.of_forall fun _ => inter_subset_left,?_,?_,?_,?_⟩
  · refine Eventually.of_forall fun n x hx y hy => ?_
    let z := Recenter.offset n x - Recenter.offset n y
    have he : ‖point n z‖ = dist x y := by
      unfold z
      rw [Recenter.sub,offset_grid hx,offset_grid hy,dist_eq_norm]
    rw [discrete,← he]
    exact hb n z (he.trans_le (small x hx.1 y hy.1).le)
  · intro r hr ε he
    filter_upwards [uniform (integrated h) s hr he] with n hn
    intro x hx y hy hxy
    let z := Recenter.offset n x - Recenter.offset n y
    have eq : point n z = x-y := by
      unfold z
      rw [Recenter.sub,offset_grid hx,offset_grid hy]
    have hd : ‖point n z‖ = dist x y := by rw [eq,dist_eq_norm]
    have ht := hn z (hxy.trans_eq hd.symm) (hd.trans_le (small x hx.1 y hy.1).le)
    rw [eq] at ht
    exact ht
  · intro x hx y hy
    by_cases eq : x = y
    · simpa [eq] using hC
    have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
    have hs : ‖x-y‖ < (side s:ℝ)/2 := by rw [← dist_eq_norm]; exact small _ hx _ hy
    have lim := (approach (integrated h) (s := s) (x := x-y) ⟨hn,hs.le⟩).abs
    have hv := (point_approx (x-y)).norm.add Cut.mesh_small
    rw [add_zero] at hv
    rw [continuousKernel,dist_eq_norm]
    apply le_of_tendsto (lim.mul hv)
    filter_upwards [(point_approx (x-y)).norm.eventually (gt_mem_nhds hs)] with n hle
    exact hb n _ hle.le
  · refine (continuous_band (integrated h) s).comp
      (continuous_fst.sub continuous_snd).continuousOn ?_
    intro z hz
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hz.2),by
      rw [← dist_eq_norm]; exact (small _ hz.1.1 _ hz.1.2).le⟩

/-- Concrete periodic sampling on one compact chart of diameter below
half the side. All mesh positions and weights are fixed explicitly. -/
def sampling (h : LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s:ℝ)/2) : Sampling s K where
  sites := grid s K
  z := fun n => position n s
  G := fun n => discrete n s
  limit := continuousKernel s
  sizeBound := (compact_kernel h s small).choose
  positive := (compact_kernel h s small).choose_spec.1
  kernel := (compact_kernel h s small).choose_spec.2
  agrees := Eventually.of_forall fun n => agrees n s
  weights := sampleWeights s
  evaluates := sample_evaluates hk hs
  control := sample_control hk hs
  weak := sample_weak hk hs

end Heat

end QuarticField
end
