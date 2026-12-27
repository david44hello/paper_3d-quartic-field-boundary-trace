-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SampleSmooth
public import QuarticField.Euclidean

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical Topology
namespace QuarticField.GridSurface
open Infrared (position)
open Surface (euclideanDist euclidean_compare euclidean_continuous euclidean_triangle euclidean_comm)

variable {n s : ℕ} {S W D : Set Space}

/-- The closed Euclidean layer of width two mesh steps around `S` in the lifted lattice. -/
def siteActive (n : ℕ) (S : Set Space) : Set Site :=
  {u | ∃ x ∈ S, euclideanDist (point n u) x ≤ 2 * mesh n}

/-- The torus layer uses the canonical representative of each site. -/
def active (n s : ℕ) (S : Set Space) : Set (Torus n s) :=
  {i | ∃ x ∈ S, euclideanDist (position n s i) x ≤ 2 * mesh n}

theorem mem_active_iff {i : Torus n s} :
    i ∈ active n s S ↔ Critical.coord i ∈ siteActive n S := Iff.rfl

/-- Number of active representatives sharing the mass at `x`. -/
def count (n s : ℕ) (S : Set Space) (x : Space) : ℕ :=
  (Finset.univ.filter fun i : Torus n s =>
    i ∈ active n s S ∧ euclideanDist (position n s i) x ≤ 4 * mesh n).card

/-- Choose a Euclidean nearest point even when the minimizer is not unique.
For the empty surface there are no active sites. -/
def projection (n s : ℕ) (hS : IsCompact S) (i : Torus n s) : Space :=
  if h : S.Nonempty then
    (hS.exists_isMinOn h (euclidean_continuous (position n s i)).continuousOn).choose
  else position n s i

theorem projection_min (hS : IsCompact S) (hne : S.Nonempty) (i : Torus n s) :
    projection n s hS i ∈ S ∧
    ∀ x ∈ S, euclideanDist (position n s i) (projection n s hS i) ≤
      euclideanDist (position n s i) x := by
  rw [projection, dite_eq_left hne]
  exact (hS.exists_isMinOn hne (euclidean_continuous (position n s i)).continuousOn).choose_spec

theorem projection_spec_E (hS : IsCompact S) {i : Torus n s} (hi : i ∈ active n s S) :
    projection n s hS i ∈ S ∧ euclideanDist (position n s i) (projection n s hS i) ≤ 2 * mesh n := by
  obtain ⟨x, hx, hd⟩ := hi
  obtain ⟨hp, hmin⟩ := projection_min hS ⟨x, hx⟩ i
  exact ⟨hp, (hmin x hx).trans hd⟩

theorem projection_spec (hS : IsCompact S) {i : Torus n s} (hi : i ∈ active n s S) :
    projection n s hS i ∈ S ∧ dist (position n s i) (projection n s hS i) ≤ 2 * mesh n := by
  obtain ⟨hp, hd⟩ := projection_spec_E hS hi
  exact ⟨hp, (euclidean_compare _ _).1.trans hd⟩

/-- Sharing at distance four and then projecting moves the surface point
by at most six mesh steps in Euclidean distance. -/
theorem projection_close_E (hS : IsCompact S) {i : Torus n s} (hi : i ∈ active n s S)
    {x : Space} (hx : euclideanDist (position n s i) x ≤ 4 * mesh n) :
    euclideanDist (projection n s hS i) x ≤ 6 * mesh n := by
  refine (euclidean_triangle _ (position n s i) _).trans ?_
  rw [euclidean_comm (projection n s hS i)]
  linarith [(projection_spec_E hS hi).2]

theorem projection_close (hS : IsCompact S) {i : Torus n s} (hi : i ∈ active n s S)
    {x : Space} (hx : dist (position n s i) x ≤ 4 * mesh n) :
    dist (projection n s hS i) x ≤ 6 * mesh n := by
  refine (dist_triangle _ (position n s i) _).trans ?_
  rw [dist_comm (projection n s hS i)]
  linarith [(projection_spec hS hi).2]

/-- The same mesh threshold works for every point in the layer. -/
theorem eventually_near_subset (hS : IsCompact S) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y : Space, euclideanDist y x ≤ 2 * mesh n → y ∈ W := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_cthickening_subset_open hW hSW
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  intro x hx y hy
  exact h (Metric.mem_cthickening_of_dist_le y x _ _ hx
    ((euclidean_compare y x).1.trans (hy.trans (by linarith))))

theorem eventually_active_subset (s : ℕ) (hS : IsCompact S) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∀ᶠ n in atTop, ∀ i ∈ active n s S, position n s i ∈ W := by
  filter_upwards [eventually_near_subset hS hW hSW] with n hn
  rintro i ⟨x, hx, h⟩
  exact hn x hx _ h

/-- No ambiguity from wrapping the layer back into the open chart. -/
theorem eventually_wrap_active (hS : IsCompact S) (hs : S ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ u ∈ siteActive n S,
      position n s (Critical.wrap n s u) = point n u ∧ Critical.wrap n s u ∈ active n s S := by
  filter_upwards [eventually_near_subset hS Metric.isOpen_ball hs] with n hn
  rintro u ⟨x, hx, h⟩
  have he := Infrared.position_wrap (s := s) (hn x hx _ h)
  rw [position, he, mem_active_iff, he]
  exact ⟨rfl, x, hx, h⟩

private theorem euclidean_of_dist_le_mesh {x y : Space} (h : dist x y ≤ mesh n) :
    euclideanDist x y ≤ 2 * mesh n :=
  (euclidean_compare x y).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Every point of the compact surface has an active representative within
one mesh step in the maximum norm, uniformly for sufficiently fine meshes. -/
theorem eventually_cover (hS : IsCompact S) (hs : S ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ∃ i ∈ active n s S, dist (position n s i) x ≤ mesh n := by
  filter_upwards [eventually_wrap_active hS hs] with n hn
  intro x hx
  have hd : dist (point n (Recenter.offset n x)) x ≤ mesh n := by
    rw [dist_comm]
    exact Recenter.close n x
  obtain ⟨he, hi⟩ := hn (Recenter.offset n x) ⟨x, hx, euclidean_of_dist_le_mesh hd⟩
  exact ⟨_, hi, by rw [he]; exact hd⟩

/-- The closed Euclidean four-step ball lies inside the open maximum-norm five-step ball.
The resulting multiplicity bound is independent of the chart and the surface. -/
theorem count_le (n s : ℕ) (S : Set Space) (x : Space) :
    count n s S x ≤ 25 ^ 3 := by
  have ha := mesh_pos n
  let F := Finset.univ.filter fun i : Torus n s => position n s i ∈ Metric.ball x (5 * mesh n)
  have hsub : count n s S x ≤ F.card := by
    apply Finset.card_le_card
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Metric.mem_ball.mpr
      (((euclidean_compare _ _).1.trans hd).trans_lt (by linarith))⟩
  have hb : (F.card : ℝ) ≤ (25 : ℝ) ^ 3 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 3)
    exact (Infrared.position_ball_count n s x (show mesh n ≤ 5 * mesh n by linarith)).trans_eq
      (by ring)
  exact hsub.trans (by exact_mod_cast hb)

theorem count_bounds (hS : IsCompact S) (hs : S ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ x ∈ S, 1 ≤ count n s S x ∧ count n s S x ≤ 25 ^ 3 := by
  filter_upwards [eventually_cover hS hs] with n hn
  intro x hx
  obtain ⟨i, hi, hd⟩ := hn x hx
  refine ⟨?_, count_le n s S x⟩
  unfold count
  exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi, (euclidean_of_dist_le_mesh hd).trans (by linarith [mesh_pos n])⟩⟩

/-- The intersection of the two closed balls of radius one mesh step
is convex and contains both endpoints. A crossing bond therefore has a
single frontier witness within one step of both endpoints. -/
theorem bond_frontier {u v : Site} (huv : adj u v)
    (hu : point n u ∈ D) (hv : point n v ∉ D) :
    ∃ x ∈ frontier D, dist (point n u) x ≤ mesh n ∧ dist (point n v) x ≤ mesh n := by
  let B := Metric.closedBall (point n u) (mesh n) ∩ Metric.closedBall (point n v) (mesh n)
  have hd : dist (point n v) (point n u) ≤ mesh n := by
    rw [dist_eq_norm]
    exact Recenter.step huv
  have huB : point n u ∈ B :=
    ⟨Metric.mem_closedBall_self (mesh_pos n).le, Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hd)⟩
  have hvB : point n v ∈ B :=
    ⟨Metric.mem_closedBall.mpr hd, Metric.mem_closedBall_self (mesh_pos n).le⟩
  have hc : IsPreconnected B :=
    ((convex_closedBall _ _).inter (convex_closedBall _ _)).isPreconnected
  by_contra hnone
  have hin (x : Space) (hx : x ∈ B) (hcl : x ∈ closure D) : x ∈ interior D := by
    by_contra hn
    apply hnone
    exact ⟨x, ⟨hcl, hn⟩, (dist_comm _ _).trans_le hx.1, (dist_comm _ _).trans_le hx.2⟩
  have hsub : B ⊆ interior D ∪ (closure D)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure D
    · exact Or.inl (hin x hx h)
    · exact Or.inr h
  have hdis : Disjoint (interior D) (closure D)ᶜ :=
    disjoint_left.mpr fun _ h hn => hn (subset_closure (interior_subset h))
  have hB := hc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    hdis hsub ⟨_, huB, hin _ huB (subset_closure hu)⟩
  exact hv (interior_subset (hB hvB))

/-- Both ends of every bond leaving `D` are in the layer, on every mesh. -/
theorem site_separation {u v : Site} (huv : adj u v)
    (hu : point n u ∈ D) (hv : point n v ∉ D) :
    u ∈ siteActive n (frontier D) ∧ v ∈ siteActive n (frontier D) := by
  obtain ⟨x, hx, hux, hvx⟩ := bond_frontier huv hu hv
  exact ⟨⟨x, hx, euclidean_of_dist_le_mesh hux⟩, ⟨x, hx, euclidean_of_dist_le_mesh hvx⟩⟩

theorem interior_exterior_separation {u v : Site} (huv : adj u v)
    (hu : point n u ∈ interior D) (hv : point n v ∈ exterior D) :
    u ∈ siteActive n (frontier D) ∧ v ∈ siteActive n (frontier D) :=
  site_separation huv (interior_subset hu) (fun h => hv (subset_closure h))

/-- The separation on the lifted lattice transfers to the actual active
set when the compact frontier lies inside the chart. -/
theorem eventually_wrapped_separation (hK : IsCompact (frontier D)) (hs : frontier D ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ u v : Site, adj u v → point n u ∈ D → point n v ∉ D →
      Critical.wrap n s u ∈ active n s (frontier D) ∧
      Critical.wrap n s v ∈ active n s (frontier D) := by
  filter_upwards [eventually_wrap_active hK hs] with n hn
  intro u v huv hu hv
  obtain ⟨ha, hb⟩ := site_separation huv hu hv
  exact ⟨(hn u ha).2, (hn v hb).2⟩

/-- If the whole closed domain fits in the chart, a torus bond leaving
the domain lifts to a genuine lattice bond for every sufficiently fine mesh. -/
theorem eventually_torus_separation (hs : closure D ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ i j : Torus n s, adj i j →
      position n s i ∈ D → position n s j ∉ D →
      i ∈ active n s (frontier D) ∧ j ∈ active n s (frontier D) := by
  obtain ⟨r, hr, hD⟩ := exists_lt_subset_ball isClosed_closure hs
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds (sub_pos.mpr hr))] with n hn
  intro i j hij hi hj
  have hpos := hD (subset_closure hi)
  rw [Metric.mem_ball, dist_zero_right, position] at hpos
  have hroom : 2 * ((Geometry.radius (Critical.coord i) : ℝ) + 1) < (period n s : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
    rw [Geometry.mesh_period]
    linarith only [hn, hpos, Recenter.radius n (Critical.coord i)]
  have hlift : adj (Critical.coord i) (Critical.coord j) := by
    apply TorusChart.lift_edge (by exact_mod_cast hroom)
    rwa [Critical.wrap_coord]
  exact site_separation hlift hi hj

end QuarticField.GridSurface
end
