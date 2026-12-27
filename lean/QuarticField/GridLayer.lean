-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridSurface
public import QuarticField.AreaSplit
public import QuarticField.AreaLower
public import QuarticField.Deficit
public import QuarticField.Dirichlet
public import QuarticField.Offset

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridLayer
open Infrared (position)
open GridSurface (active)
open QuarticField.Geometry (distance)
open SharpEnergy (Growth atoms atoms_total)

variable {n s : ℕ} {S D : Set Space} {A R : ℝ}

/-- Auxiliary capped maximum-norm distance to the surface with a one-mesh offset. -/
def rho (n s : ℕ) (S : Set Space) (i : Torus n s) : ℝ :=
  if S.Nonempty then min 1 (Metric.infDist (position n s i) S + mesh n) else 1

theorem rho_le_one (i : Torus n s) : rho n s S i ≤ 1 := by
  unfold rho
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem mesh_le_rho (ha : mesh n ≤ 1) (i : Torus n s) : mesh n ≤ rho n s S i := by
  unfold rho
  split
  · exact le_min ha (le_add_of_nonneg_left Metric.infDist_nonneg)
  · exact ha

theorem rho_le_of_mem {p : Space} (hp : p ∈ S) (i : Torus n s) :
    rho n s S i ≤ dist (position n s i) p + mesh n := by
  rw [rho, ite_eq_left (show S.Nonempty from ⟨p, hp⟩)]
  exact (min_le_right _ _).trans (add_le_add (Metric.infDist_le_dist_of_mem hp) le_rfl)

/-- Maximum of the three shortest periodic coordinate displacements,
in physical units. -/
def periodicSup (x y : Torus n s) := mesh n * (Infrared.radius x y : ℝ)

theorem periodicSup_le (x y : Torus n s) : periodicSup x y ≤ distance x y :=
  Geometry.radius_distance x y

theorem periodicSup_triangle (x y z : Torus n s) :
    periodicSup x z ≤ periodicSup x y + periodicSup y z := by
  unfold periodicSup
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Infrared.r_triangle x y z) (mesh_pos n).le

theorem periodicSup_adj {x y : Torus n s} (h : adj x y) : periodicSup x y ≤ mesh n :=
  mul_le_of_le_one_right (mesh_pos n).le (by exact_mod_cast Infrared.adjacent h)

theorem periodicSup_eq (x y : Torus n s) :
    periodicSup x y = ‖position n s (x - y)‖ := by
  rw [position, Comparison.norm_point_radius]
  rfl

/-- A short displacement from a point sufficiently far from the chart faces
lands at the canonical lift. -/
theorem dist_eq_of_room {x y : Torus n s}
    (h : periodicSup x y + ‖position n s y‖ < (side s : ℝ) / 2) :
    dist (position n s x) (position n s y) = periodicSup x y := by
  have hchart : point n (Critical.coord (x - y) + Critical.coord y) ∈ chart s := by
    rw [chart, Metric.mem_ball, dist_zero_right, Recenter.add]
    rw [periodicSup_eq] at h
    exact (norm_add_le _ _).trans_lt h
  have he : Critical.wrap n s (Critical.coord (x - y) + Critical.coord y) = x := by
    have hadd (u v : Site) : Critical.wrap n s (u + v) =
        Critical.wrap n s u + Critical.wrap n s v := by
      ext; simp [Critical.wrap]
    rw [hadd, Critical.wrap_coord, Critical.wrap_coord, sub_add_cancel]
  have hcoord := Infrared.position_wrap hchart
  rw [he] at hcoord
  rw [periodicSup_eq, dist_eq_norm]
  simp only [position, hcoord, Recenter.add, add_sub_cancel_right]

/-- For lifts of norm less than one eighth of the side, the periodic
maximum-norm displacement bounds the distance between the lifts. -/
theorem dist_le_of_small {x y : Torus n s} (hx : ‖position n s x‖ < (side s : ℝ) / 8)
    (hy : ‖position n s y‖ < (side s : ℝ) / 8) :
    dist (position n s x) (position n s y) ≤ periodicSup x y := by
  rcases lt_or_ge (periodicSup x y) ((side s : ℝ) / 4) with h | h
  · exact (dist_eq_of_room (by linarith [norm_nonneg (position n s y)])).le
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)

/-- Within half a physical unit of an active site one may measure distance
using the canonical representatives. -/
theorem rho_near {x y : Torus n s} (hy : y ∈ active n s S)
    (hsmall : ‖position n s y‖ < (side s : ℝ) / 8) (hxy : periodicSup x y ≤ 1 / 2) :
    rho n s S x ≤ periodicSup x y + 3 * mesh n := by
  have hside : (2 : ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
  have he : dist (position n s x) (position n s y) = periodicSup x y :=
    dist_eq_of_room (by linarith)
  obtain ⟨p, hp, hd⟩ := hy
  have hdist := (Surface.euclidean_compare (position n s y) p).1.trans hd
  refine (rho_le_of_mem hp x).trans ?_
  linarith only [he, hdist, dist_triangle (position n s x) (position n s y) p]

theorem rho_edge {x y : Torus n s} (ha : mesh n ≤ 1 / 2) (hy : y ∈ active n s S)
    (hsmall : ‖position n s y‖ < (side s : ℝ) / 8) (hxy : adj x y) :
    rho n s S x ≤ 4 * mesh n := by
  have hb := periodicSup_adj hxy
  exact (rho_near hy hsmall (hb.trans ha)).trans (by linarith)

theorem rho_sep (x : Torus n s) {y : Torus n s} (hy : y ∈ active n s S)
    (hsmall : ‖position n s y‖ < (side s : ℝ) / 8) :
    rho n s S x / 3 ≤ distance x y + mesh n := by
  have hd : 0 ≤ distance x y := Real.sqrt_nonneg _
  have hb := periodicSup_le x y
  rcases le_total (periodicSup x y) (1 / 2) with h | h
  · linarith only [hd, hb, rho_near hy hsmall h]
  · linarith only [h, hb, rho_le_one (S := S) x, mesh_pos n]

/-- Convert the measure estimate into a sum over the indices of a ball,
without any injectivity assumption on the locations. -/
theorem sum_ball_le {I : Type} [Fintype I] {z : I → Space} {m : I → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hA : 0 ≤ A) (hg : Growth (atoms z m).total A (mesh n))
    (p : Space) {r : ℝ} (hr : mesh n ≤ r) :
    (∑ i ∈ Finset.univ.filter (fun i => z i ∈ Metric.ball p r), m i) ≤ A * r ^ 2 := by
  have he : (atoms z m).total (Metric.ball p r) =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => z i ∈ Metric.ball p r), m i) := by
    rw [atoms_total, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => hm i),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hm i)]
    by_cases hi : z i ∈ Metric.ball p r <;> simp [hi]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← he]
  exact hg p r hr ((mesh_pos n).trans_le hr)

/-- Recenter at any nonzero mass in the periodic ball. All nonzero terms
then have their canonical lifts in the open ball of radius `3 * t`. -/
theorem periodic_growth {m : Torus n s → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hsmall : ∀ i, m i ≠ 0 → ‖position n s i‖ < (side s : ℝ) / 8)
    (hA : 0 ≤ A) (hg : Growth (atoms (position n s) m).total A (mesh n))
    (x : Torus n s) (t : ℝ) (ht : mesh n ≤ t) :
    Surface.ballMass m (fun y => distance x y + mesh n) t ≤ 9 * A * t ^ 2 := by
  have ha := mesh_pos n
  by_cases h : ∃ j, m j ≠ 0 ∧ distance x j + mesh n ≤ t
  · obtain ⟨j, hj, hxj⟩ := h
    have hball (i : Torus n s) (hi : m i ≠ 0) (hxi : distance x i + mesh n ≤ t) :
        position n s i ∈ Metric.ball (position n s j) (3 * t) := by
      have hix := periodicSup_le i x
      rw [Geometry.distance_symm] at hix
      exact ((dist_le_of_small (hsmall i hi) (hsmall j hj)).trans
        (periodicSup_triangle i x j)).trans_lt (by linarith [periodicSup_le x j])
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter
          (fun i => position n s i ∈ Metric.ball (position n s j) (3 * t)), m i := by
        rw [Surface.ballMass, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : m i = 0
        · simp [hi]
        by_cases hxi : distance x i + mesh n ≤ t
        · simp [hxi, hball i hi hxi]
        · rw [ite_eq_right hxi]
          split
          · exact hm i
          · exact le_rfl
      _ ≤ A * (3 * t) ^ 2 := sum_ball_le hm hA hg _ (by linarith)
      _ = _ := by ring
  · rw [Surface.ballMass, Finset.sum_eq_zero]
    · positivity
    · intro i hi
      by_contra hn
      exact h ⟨i, hn, (Finset.mem_filter.mp hi).2⟩

/-- Transfer the closed Euclidean four-step count to the real denominator
appearing in the surface integrals. -/
theorem split_counts (hS : IsCompact S) (hs : S ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ x ∈ S,
      1 ≤ AreaSplit.count (position n s) (active n s S) (mesh n) x ∧
      AreaSplit.count (position n s) (active n s S) (mesh n) x ≤ (25 : ℝ) ^ 3 := by
  filter_upwards [GridSurface.count_bounds hS hs] with n hn
  intro x hx
  rw [AreaSplit.count_eq_card]
  change 1 ≤ (GridSurface.count n s S x : ℝ) ∧ (GridSurface.count n s S x : ℝ) ≤ (25 : ℝ) ^ 3
  exact_mod_cast hn x hx

/-- Assemble the periodic estimates on one mesh, retaining both bounds on
the actual split masses, including the lower bound at every active site. -/
theorem layer_at {c : ℝ} (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (hc : 0 < c)
    (lower : ∀ p ∈ S, c * mesh n ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p (mesh n)))
    (ha : mesh n ≤ 1 / 2)
    (small : ∀ i ∈ active n s S, ‖position n s i‖ < (side s : ℝ) / 8)
    (counts : ∀ x ∈ S,
      1 ≤ AreaSplit.count (position n s) (active n s S) (mesh n) x ∧
      AreaSplit.count (position n s) (active n s S) (mesh n) x ≤ (25 : ℝ) ^ 3) :
    let m := fun i => AreaSplit.mass (position n s) (active n s S) (mesh n) S i
    Surface.Layer m (rho n s S) (c / 25 ^ 3) (9 * (25 * A)) ∧
      (∀ i ∈ active n s S, c / 25 ^ 3 * mesh n ^ 2 ≤ m i) ∧
      (∀ i, m i ≤ 25 * A * mesh n ^ 2) := by
  intro m
  have cover x hx := (counts x hx).1
  have overlap x hx := (counts x hx).2
  have nonneg (i) : 0 ≤ m i := AreaSplit.mass_nonneg _ _ _ _ _
  have mem (i) (hi : m i ≠ 0) : i ∈ active n s S := by
    by_contra hn
    exact hi (AreaSplit.mass_inactive _ _ _ hn)
  have lo (i) (hi : i ∈ active n s S) : c / 25 ^ 3 * mesh n ^ 2 ≤ m i := by
    -- The active witness gives the full Euclidean bound even at distance 2a.
    obtain ⟨p, hp, hd⟩ := hi
    exact AreaSplit.mass_lower hS area (mesh_pos n) cover overlap ⟨p, hp, hd⟩ hp hd (lower p hp)
  refine ⟨?_, lo, AreaSplit.mass_upper hS hA area (mesh_pos n) cover⟩
  refine ⟨by positivity, by positivity, nonneg, fun i hi => lo i (mem i hi),
    mesh_le_rho (by linarith), rho_le_one, ?_, ?_, ?_⟩
  · intro u t _ ht hut
    exact rho_edge ha (mem t ht) (small t (mem t ht)) hut
  · intro x y hy
    exact rho_sep x (mem y hy) (small y (mem y hy))
  · exact periodic_growth nonneg (fun i hi => small i (mem i hi))
      (by positivity) (AreaSplit.mass_growth hS hA area cover)

/-- The constants depend only on the bounded regular domain. For each
admissible torus side the layer and mass estimates hold simultaneously
on fine enough meshes. The nonzero sites are exactly the active ones. -/
theorem layer_bounds (hD : BoundedDomain D) :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ s : ℕ,
      frontier D ⊆ Metric.ball (0 : Space) ((side s : ℝ) / 8) →
      ∀ᶠ n in atTop,
        let S := frontier D
        let m := fun i => AreaSplit.mass (position n s) (active n s S) (mesh n) S i
        Surface.Layer m (rho n s S) c (9 * B) ∧
          (∀ i ∈ active n s S, c * mesh n ^ 2 ≤ m i) ∧
          (∀ i, m i ≤ B * mesh n ^ 2) ∧
          (∀ i, m i ≠ 0 ↔ i ∈ active n s S) := by
  have hS : IsCompact (frontier D) :=
    hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨A, hA, area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨c, δ, hc, hδ, lower⟩ := AreaLower.surface_lower_bounded hD
  refine ⟨c / 25 ^ 3, 25 * A, by positivity, by positivity, ?_⟩
  intro s hs
  have hchart : frontier D ⊆ chart s :=
    hs.trans (Metric.ball_subset_ball (by linarith [(Nat.cast_nonneg (side s) : (0 : ℝ) ≤ _)]))
  filter_upwards [split_counts hS hchart, GridSurface.eventually_active_subset s hS
    Metric.isOpen_ball hs, Cut.mesh_small.eventually (gt_mem_nhds hδ),
    Cut.mesh_small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n counts inside hn ha
  have small (i) (hi : i ∈ active n s (frontier D)) : ‖position n s i‖ < (side s : ℝ) / 8 := by
    simpa only [Metric.mem_ball, dist_zero_right] using inside i hi
  obtain ⟨layer, lo, up⟩ := layer_at hS hA area hc
    (fun p hp => lower p hp _ (mesh_pos n) hn.le) ha.le small counts
  refine ⟨layer, lo, up, ?_⟩
  intro i
  constructor
  · intro hi
    by_contra h
    exact hi (AreaSplit.mass_inactive _ _ _ h)
  · intro hi
    exact ((show 0 < c / 25 ^ 3 * mesh n ^ 2 from
      mul_pos (by positivity) (pow_pos (mesh_pos n) _)).trans_le (lo i hi)).ne'

/-- The periodic layer hypothesis for a frontier of radius at most `R`
and a torus of side greater than `8 * (R + 1)`. -/
theorem layer (hD : BoundedDomain D) (hR : frontier D ⊆ Metric.closedBall (0 : Space) R)
    (hs : 8 * (R + 1) < (side s : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      Surface.Layer
        (fun i => AreaSplit.mass (position n s) (active n s (frontier D)) (mesh n) (frontier D) i)
        (rho n s (frontier D)) c C := by
  obtain ⟨c, B, hc, hB, h⟩ := layer_bounds hD
  exact ⟨c, 9 * B, hc, by positivity,
    (h s (hR.trans (Metric.closedBall_subset_ball (by linarith)))).mono fun _ hn => hn.1⟩

end QuarticField.GridLayer
end
