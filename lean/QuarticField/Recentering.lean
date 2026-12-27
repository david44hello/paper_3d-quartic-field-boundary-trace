-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedRegion
public import QuarticField.DensityPass

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Recenter
variable {U K W : Set Space} {n s : ℕ}

theorem add (n : ℕ) (x d : Site) : point n (x+d) = point n x + point n d := by
  ext; simp [point,mul_add]

theorem sub (n : ℕ) (x d : Site) : point n (x-d) = point n x - point n d := by
  ext; simp [point,mul_sub]

def offset (n : ℕ) (z : Space) : Site := fun i => ⌊z i / mesh n⌋

theorem close (n : ℕ) (z : Space) : dist z (point n (offset n z)) ≤ mesh n := by
  have ha := mesh_pos n
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg ha.le]
  intro i
  have h1 := (le_div_iff₀' ha).mp (Int.floor_le (z i / mesh n))
  have h2 := (div_lt_iff₀' ha).mp (Int.lt_floor_add_one (z i / mesh n))
  rw [Pi.sub_apply,point,Real.norm_eq_abs,abs_le,offset]
  constructor <;> linarith

theorem sites (n : ℕ) (hb : Bornology.IsBounded W) :
    ∃ B : Finset Site, ∀ x, x ∈ B ↔ point n x ∈ W := by
  obtain ⟨B,h⟩ := Evaluation.sites_finite n hb.isCompact_closure
  exact ⟨B.filter (fun x => point n x ∈ W), fun x =>
    Finset.mem_filter.trans ⟨And.right,fun hx => ⟨h _ (subset_closure hx),hx⟩⟩⟩

theorem radius (n : ℕ) (x : Site) : mesh n * (Geometry.radius x : ℝ) ≤ ‖point n x‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natAbs)
  have hz := congrArg (fun v : ℤ => (v:ℝ)) (Int.natCast_natAbs (x i))
  simp only [Int.cast_abs,Int.cast_natCast] at hz
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm (point n x) i)
  rw [Geometry.radius,hi,hz,point,Real.norm_eq_abs,abs_mul,abs_of_pos (mesh_pos n)]

theorem fits {r : ℝ} (he : r + mesh n < (side s:ℝ)/2) {B : Finset Site}
    (hb : ∀ x, x ∈ B ↔ point n x ∈ Metric.ball 0 r) : TorusChart.Fits n s B := by
  intro i hi
  have hu := (hb i).mp hi
  rw [Metric.mem_ball,dist_zero_right] at hu
  have ha := mesh_pos n
  have hh : 2 * ((Geometry.radius i:ℝ) + 1) < (period n s:ℝ) := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [Geometry.mesh_period]
    linarith only [he,hu,radius n i]
  exact_mod_cast hh

theorem step {i j : Site} (ha : adj i j) : ‖point n j - point n i‖ ≤ mesh n := by
  rw [pi_norm_le_iff_of_nonneg (mesh_pos n).le]
  obtain ⟨k,hk,ho⟩ := ha
  intro l
  by_cases h : l = k
  · subst l
    rcases hk with he | he <;>
      simp [point,he,mul_add,mul_sub,Real.norm_eq_abs,abs_of_pos (mesh_pos n)]
  · simp [point,ho l h,(mesh_pos n).le]

theorem room {B D : Finset Site} {z : Space} {r : ℝ}
    (hb : ∀ x, x ∈ B ↔ point n x ∈ Metric.ball 0 r)
    (hd : ∀ x, ‖point n x‖ ≤ r + ‖z‖ + 2 → x ∈ D) (hm : mesh n ≤ 1) :
    Shifted.Room B D (offset n z) := by
  let d := offset n z
  have hh (i) (hi : i ∈ B) : ‖point n (i+d)‖ ≤ r + ‖z‖ + 1 := by
    have hu := (hb i).mp hi
    rw [Metric.mem_ball,dist_zero_right] at hu
    have h1 : ‖point n d‖ - ‖z‖ ≤ mesh n :=
      (norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm,dist_comm]; exact close n z)
    rw [add]
    linarith only [norm_add_le (point n i) (point n d),hu,h1,hm]
  refine ⟨fun i hi => hd _ ((hh i hi).trans (by linarith)),fun j hj => hd _ ?_⟩
  obtain ⟨i,hi,he⟩ := TorusChart.exterior_neighbor hj
  have hs := step (n := n) ((Shifted.adjacent (d := d)).mp he)
  change ‖point n (j+d)‖ ≤ _
  linarith only [hm,hs,hh i hi,norm_sub_norm_le (point n (j+d)) (point n (i+d))]

/-- A single compact set and open buffer around zero work in the
translated chart for every sufficiently fine mesh. -/
theorem chart (hs : Encloses U s) :
    ∃ (z : Space) (r : ℝ) (K : Set Space),
      Bornology.IsBounded K ∧ closure K ⊆ Metric.ball 0 r ∧
      ∀ᶠ n in atTop, r + mesh n < (side s:ℝ)/2 ∧
        ∀ x, point n x ∈ U → point n (x - offset n z) ∈ K := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨a,ha,hu⟩ := exists_lt_subset_ball isClosed_closure hz
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨r,hr,hr'⟩ := exists_between hb'
  refine ⟨z,r,Metric.closedBall 0 b,Metric.isBounded_closedBall,?_,?_⟩
  · rw [Metric.isClosed_closedBall.closure_eq]; exact Metric.closedBall_subset_ball hr
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds (sub_pos.mpr hb)),
    Cut.mesh_small.eventually (gt_mem_nhds (sub_pos.mpr hr'))] with n h1 h2
  refine ⟨by linarith only [h2],fun x hx => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,sub,← dist_eq_norm]
  exact (dist_triangle _ z _).trans (by
    linarith only [Metric.mem_ball.mp (hu (subset_closure hx)),close n z,h1])

end Recenter

end QuarticField
end
