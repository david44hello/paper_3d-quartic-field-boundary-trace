-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.EuclideanCollar
public import QuarticField.GridLayer
public import QuarticField.GridTrace
public import QuarticField.SurfaceNet
public import QuarticField.Lower

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Classical
namespace QuarticField.Surface
open QuarticField.Geometry Inputs GridSurface

variable {s n : ℕ} {S D : Set Space} {R₀ r C : ℝ} {p : Parameters}

/-- On a nonempty frontier the layer radius, the tube radius and the
radius used for the barrier agree, including their mesh offset. -/
theorem gridRho_eq_layer (hne : S.Nonempty) :
    gridRho S s n = GridLayer.rho n s S := by
  funext i
  rw [GridLayer.rho, ite_eq_left hne]
  rfl

theorem gridRho_eq_barrier (S : Set Space) (s n : ℕ) :
    gridRho S s n = barrierRho S (n := n) (s := s) := rfl

theorem grid_active_iff (hS : IsCompact S) (hne : S.Nonempty) (i : Torus n s) :
    i ∈ active n s S ↔ euclideanTo S (gridPoint i) ≤ 2 * mesh n := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact (euclidean_le hz (gridPoint i)).trans h
  · intro h
    obtain ⟨z,hz,he⟩ := euclidean_attained hS hne (gridPoint i)
    exact ⟨z,hz,he.symm.trans_le h⟩

/-- Identification with periodic distances at one mesh. The chosen
projection attains the periodic minimum with its canonical lift. -/
structure PeriodicGrid (hS : IsCompact S) (s n : ℕ) : Prop where
  layer : ∀ i : Torus n s, i ∈ active n s S ↔ periodicSurfaceDistance S i ≤ 2 * mesh n
  sharing : ∀ (i : Torus n s) (z : Space), z ∈ S →
    (euclideanDist (gridPoint i) z ≤ 4 * mesh n ↔ periodicSurfaceDistance {z} i ≤ 4 * mesh n)
  nearest : ∀ i ∈ active n s S,
    let z := projection n s hS i
    z ∈ S ∧ euclideanDist (gridPoint i) z = periodicSurfaceDistance S i ∧
      periodicSurfaceDistance {z} i = periodicSurfaceDistance S i ∧
      ∀ y ∈ S, periodicSurfaceDistance S i ≤ periodicSurfaceDistance {y} i

/-- A compact interior chart suffices for all three identifications.
Strict clearance leaves the two closed mesh tests unchanged at equality. -/
theorem grid_periodic (hS : IsCompact S) (hne : S.Nonempty) (inside : S ⊆ QuarticField.chart s) :
    ∀ᶠ n in atTop, PeriodicGrid hS s n := by
  obtain ⟨τ,hτ,room⟩ := hS.exists_thickening_subset_open Metric.isOpen_ball inside
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds (by positivity : 0 < τ / 4))] with n ha
  have h2 : 2 * mesh n < τ := by linarith
  have h4 : 4 * mesh n < τ := by linarith
  have test {a b t : ℝ} (ht : t < τ) (h : min τ a ≤ b ∧ b ≤ a) : a ≤ t ↔ b ≤ t :=
    ⟨h.2.trans, fun hb => (min_le_iff.mp (h.1.trans hb)).resolve_left ht.not_ge⟩
  constructor
  · exact fun i => (grid_active_iff hS hne i).trans
      (test h2 (periodicSurfaceDistance_compare hS hne room i))
  · exact fun i _ hz => test h4 (periodicPointDistance_compare room hz i)
  · intro i hi
    let z := projection n s hS i
    obtain ⟨hz,hd⟩ := projection_spec_E hS hi
    change euclideanDist (gridPoint i) z ≤ 2 * mesh n at hd
    have hmin := (projection_min hS hne i).2
    have he : euclideanTo S (gridPoint i) = euclideanDist (gridPoint i) z := by
      obtain ⟨y,hy,hy'⟩ := euclidean_attained hS hne (gridPoint i)
      exact le_antisymm (euclidean_le hz _) ((hmin y hy).trans_eq hy'.symm)
    have hq := periodicSurfaceDistance_compare hS hne room i
    rw [he, min_eq_right (hd.trans h2.le)] at hq
    have hf (y : Space) (hy : y ∈ S) : periodicSurfaceDistance S i ≤ periodicSurfaceDistance {y} i :=
      hq.2.trans ((le_min (hd.trans h2.le) (hmin y hy)).trans
        (periodicPointDistance_compare room hy i).1)
    exact ⟨hz,le_antisymm hq.1 hq.2,
      le_antisymm ((periodicPointDistance_compare room hz i).2.trans hq.1) (hf z hz),hf⟩

/-- All sites sharing the surface element at z, using periodic distances in
both tests. -/
def periodicContributors (S : Set Space) (s n : ℕ) (z : Space) : Finset (Torus n s) :=
  Finset.univ.filter fun i =>
    periodicSurfaceDistance S i ≤ 2 * mesh n ∧ periodicSurfaceDistance {z} i ≤ 4 * mesh n

theorem PeriodicGrid.count_eq {hS : IsCompact S} (h : PeriodicGrid hS s n) {z : Space}
    (hz : z ∈ S) : GridSurface.count n s S z = (periodicContributors S s n z).card := by
  unfold GridSurface.count periodicContributors
  apply congrArg Finset.card
  exact Finset.filter_congr fun i _ => and_congr (h.layer i) (h.sharing i z hz)

/-- The actual mass, including its zero extension, is the integral of the
equal periodic shares. Only values on S enter this identity. -/
theorem PeriodicGrid.masses_eq {hS : IsCompact S} (h : PeriodicGrid hS s n) (i : Torus n s) :
    masses S s n i = ∫ z,
      (if i ∈ periodicContributors S s n z then (1 : ℝ) else 0) /
        ((periodicContributors S s n z).card : ℝ) ∂surfaceMeasure S := by
  unfold masses AreaSplit.mass
  refine integral_congr_ae ?_
  filter_upwards [AreaSplit.ae_surface hS] with z hz
  rw [AreaSplit.share, split_count, h.count_eq hz]
  simp only [Set.indicator, AreaSplit.patch, mem_ofPred_eq, periodicContributors,
    Finset.mem_filter, Finset.mem_univ, true_and, h.layer, Infrared.position,
    h.sharing i z hz]

/-- The support of the split masses is the closed periodic layer, including
its outer edge. This identification needs no unit margin. -/
theorem grid_pins_periodic (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (inside : frontier D ⊆ QuarticField.chart s) :
    ∀ᶠ n in atTop, ∀ i : Torus n s,
      masses (frontier D) s n i ≠ 0 ↔ periodicSurfaceDistance (frontier D) i ≤ 2 * mesh n := by
  obtain ⟨c,_,hc,_,hb⟩ := masses_bounds hD inside
  filter_upwards [grid_periodic (frontier_compact hD) hne inside, hb] with n hg hm
  intro i
  rw [← hg.layer i]
  exact ⟨fun hi => by_contra fun hn => hi (masses_inactive hn),
    fun hi => ((mul_pos hc (pow_pos (mesh_pos n) 2)).trans_le (hm i hi).1).ne'⟩

private theorem grid_room (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀)
    (hs : 8 * (R₀ + 1) < (side s : ℝ)) :
    frontier D ⊆ QuarticField.chart s ∧
      ∃ t : ℝ, frontier D ⊆ Metric.ball (0 : Space) t ∧ 8 * (t + 1) < (side s : ℝ) := by
  have hside : (0:ℝ) ≤ side s := Nat.cast_nonneg _
  obtain ⟨t,ht,ht'⟩ := exists_between (show R₀ < (side s : ℝ)/8 - 1 by linarith)
  exact ⟨hR.trans (Metric.closedBall_subset_ball (by linarith)),
    t,hR.trans (Metric.closedBall_subset_ball ht),by linarith⟩

/-- Geometry and summability at one common mesh threshold. In particular,
the set defined using the Euclidean tube is precisely the support of
the split masses, including every point at equality in the tube test. -/
theorem grid_geometry (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ)) :
    ∃ c L B : ℝ, 0 < c ∧ 0 ≤ L ∧ 0 ≤ B ∧ ∀ᶠ n in atTop,
      Layer (masses (frontier D) s n) (gridRho (frontier D) s n) c L ∧
      (∀ i, masses (frontier D) s n i ≠ 0 ↔ i ∈ active n s (frontier D)) ∧
      WeightedRow (gridRho (frontier D) s n) B := by
  obtain ⟨c,L,hc,hL,h⟩ := GridLayer.layer_bounds hD
  obtain ⟨B,hB,hballs⟩ := weighted_balls_grid hD hne (grid_room hR hs).1
  have hsmall : frontier D ⊆ Metric.ball (0 : Space) ((side s : ℝ)/8) :=
    hR.trans (Metric.closedBall_subset_ball (by linarith))
  refine ⟨c,9*L,2*B*R s,hc,by positivity,by unfold R; positivity,?_⟩
  filter_upwards [h s hsmall, hballs] with n hn hb
  have hl : Layer (masses (frontier D) s n) (gridRho (frontier D) s n) c (9*L) := by
    rw [gridRho_eq_layer hne]
    exact hn.1
  exact ⟨hl,hn.2.2.2,weightedRow_of_balls hl hB hb⟩

/-- Divide the two counting-measure potentials by cell volume. Passing to
the periodic Euclidean radius costs at most a factor two in their common
constant, uniformly in the nonnegative penalty. -/
theorem grid_potentials_euclidean (spin : PairInequalities) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      let m := masses (frontier D) s n
      ∀ i, -(A / periodicRho (frontier D) i) ≤ pinnedPotential p m i / mesh n ^ 3 ∧
        ∀ k : ℝ, 0 ≤ k → -(A / periodicRho (frontier D) i) ≤ torusPotential p m k i / mesh n ^ 3 := by
  obtain ⟨c,L,_,_,_,_,hg⟩ := grid_geometry hD hne hR hs
  obtain ⟨A,hA,h⟩ := both_potentials spin add dom small dir bump
    (m := masses (frontier D) s) (ρ := gridRho (frontier D) s) (c := c) (D := L)
    (hg.mono fun _ hn => hn.1)
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hg,h] with n hn hp
  intro m i
  have hi := hn.1.positive i
  obtain ⟨hl,hu⟩ := periodicRho_compare (frontier_compact hD) hne (grid_unit_room hR hs) i
  have ht : A / gridRho (frontier D) s n i ≤ 2*A / periodicRho (frontier D) i :=
    (div_le_div_iff₀ hi (hi.trans_le hl)).mpr
      ((mul_le_mul_of_nonneg_left hu hA).trans_eq (by ring))
  have step {v : ℝ} (hv : -(A / gridRho (frontier D) s n i * mesh n ^ 3) ≤ v) :
      -(2*A / periodicRho (frontier D) i) ≤ v / mesh n ^ 3 := by
    rw [le_div_iff₀ (pow_pos (mesh_pos n) 3), neg_mul]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right ht (pow_pos (mesh_pos n) 3).le)).trans hv
  exact ⟨step (hp i).1,fun k hk => step ((hp i).2 k hk)⟩

/-- The collar bound and the periodic layer estimates for the same masses.
The geometric assumptions for the discrete comparison have been discharged
using the continuum Taylor input and the nonempty regular frontier. -/
theorem grid_collar (spin : PairInequalities) (skel : FirstSkeleton) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ c L U : ℝ, 0 < c ∧ 0 ≤ L ∧ 0 < U ∧ ∀ᶠ n in atTop,
      Layer (masses (frontier D) s n) (gridRho (frontier D) s n) c L ∧
      (∀ i, masses (frontier D) s n i ≠ 0 ↔ i ∈ active n s (frontier D)) ∧
      ∀ u, (∑ x, weight (gridRho (frontier D) s n) x *
        dirichlet p (masses (frontier D) s n) x u) ≤ U * gridRho (frontier D) s n u := by
  obtain ⟨c,L,B,hc,hL,hB,hg⟩ := grid_geometry hD hne hR hs
  obtain ⟨t,ht,hside⟩ := (grid_room hR hs).2
  have hS := frontier_compact hD
  have hp : ∀ᶠ n in atTop, ∀ i, euclideanTo (frontier D) (gridPoint i) ≤ 2 * mesh n →
      masses (frontier D) s n i ≠ 0 := by
    filter_upwards [hg] with n hn
    exact fun i hi => (hn.2.1 i).mpr ((grid_active_iff hS hne i).mpr hi)
  obtain ⟨U,_,hu⟩ := pinned_collar_of_grid spin skel add dom small dir bump
    (m := masses (frontier D) s) (ρ := gridRho (frontier D) s) (c := c) (D := L)
    (hg.mono fun _ hn => hn.1) ⟨B,hB,hg.mono fun _ hn => hn.2.2⟩ hS hne ht hside hr hC tube
    hp (Eventually.of_forall fun _ _ => rfl)
  refine ⟨c,L,max 1 U,hc,hL,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hg,hu] with n hn hw
  exact ⟨hn.1,hn.2.1,fun u => (hw u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn.1.positive u).le)⟩

/-- Lemma 4.2 on a large chart. The kernel uses the split Euclidean masses,
and both radii use the periodic Euclidean distance. The same constant works
at every site, including pins, on every sufficiently fine mesh. -/
theorem grid_collar_euclidean (spin : PairInequalities) (skel : FirstSkeleton) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n in atTop,
      let m := masses (frontier D) s n
      let ρ := fun x : Torus n s => min 1 (periodicSurfaceDistance (frontier D) x + mesh n)
      ∀ u, (∑ x, dirichlet p m u x * (mesh n ^ 3 * ρ x ^ (-(3/4 : ℝ)))) ≤ U * ρ u := by
  obtain ⟨_,_,U,_,_,hU,h⟩ :=
    grid_collar spin skel add dom small dir bump hD hne hR hs hr hC tube
  refine ⟨U,hU,?_⟩
  filter_upwards [h] with n hn
  exact periodic_collar_of_grid spin (frontier_compact hD) hne (grid_unit_room hR hs) hU.le hn.2.2

/-- Sharp row, second distance moment, and near-diagonal lower bound on
the actual grid. The collar has a mesh threshold independent of k. The
other estimates share a threshold which can depend on k. The lower
bound holds even when one or both arguments are outside the layer. -/
theorem grid_rows (spin : PairInequalities) (exit : SimonLieb)
    (skel : FirstSkeleton) (add : AddBonds) (dom : GaussianDomination p)
    (small : SmallCubes p) (dir : DirichletColumns) (bump : ChartMoments p)
    (free : GreenLower) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ c L U k₀ A N b η : ℝ,
      0 < c ∧ 0 ≤ L ∧ 0 < U ∧ 0 < k₀ ∧ 0 < A ∧ 0 < N ∧ 0 < b ∧ 0 < η ∧
      (∀ᶠ n in atTop,
        Layer (masses (frontier D) s n) (gridRho (frontier D) s n) c L ∧
        ∀ u, (∑ x, weight (gridRho (frontier D) s n) x *
          dirichlet p (masses (frontier D) s n) x u) ≤ U * gridRho (frontier D) s n u) ∧
      ∀ k ≥ k₀, ∀ᶠ n in atTop,
        let m := masses (frontier D) s n
        let P := torusPair p m k
        (∀ z ∈ active n s (frontier D),
          row m P z ≤ 1/k + A * Real.sqrt k / k^2 ∧
          k * (∑ i, m i * P z i * distance i z ^ 2) ≤ N * k ^ (-(2/3 : ℝ))) ∧
        (∀ x y : Torus n s, distance x y + mesh n ≤ η/k →
          b / (distance x y + mesh n) ≤ P x y) := by
  obtain ⟨c,L,U,hc,hL,hU,h⟩ :=
    grid_collar spin skel add dom small dir bump hD hne hR hs hr hC tube
  obtain ⟨K,hK,hpair⟩ := Infrared.pair_lemma spin add dom small dir bump s
  have geom := h.mono fun _ hn => hn.1
  have collar := h.mono fun _ hn => hn.2.2
  obtain ⟨k₁,A,N,hk₁,hA,hN,hu⟩ :=
    rows_from_collar spin exit skel add small hc hK.le hU.le hpair geom collar
  obtain ⟨k₂,b,η,hk₂,hb,hη,hl⟩ := uniform_lower spin add small free hL hpair geom
  refine ⟨c,L,U,max k₁ k₂,A,N,b,η,hc,hL,hU,by positivity,hA,hN,hb,hη,geom.and collar,?_⟩
  intro k hk
  filter_upwards [h, hu k ((le_max_left _ _).trans hk), hl k ((le_max_right _ _).trans hk)]
    with n hn hrow hlow
  exact ⟨fun z hz => hrow z ((hn.2.1 z).mpr hz),hlow⟩

/-- Lemma 4.3 with both arguments and the row sum restricted to the closed
periodic Euclidean layer. The leading coefficient in the row is one. -/
theorem grid_rows_euclidean (spin : PairInequalities) (exit : SimonLieb)
    (skel : FirstSkeleton) (add : AddBonds) (dom : GaussianDomination p)
    (small : SmallCubes p) (dir : DirichletColumns) (bump : ChartMoments p)
    (free : GreenLower) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ k₀ A b η : ℝ, 0 < k₀ ∧ 0 < A ∧ 0 < b ∧ 0 < η ∧ ∀ k ≥ k₀, ∀ᶠ n in atTop,
      let m := masses (frontier D) s n
      let G := torusPair p m k
      let Λ := Finset.univ.filter fun i : Torus n s =>
        periodicSurfaceDistance (frontier D) i ≤ 2 * mesh n
      (∀ z ∈ Λ, (∑ i ∈ Λ, m i * G z i) ≤ (1 + A / Real.sqrt k) / k) ∧
      ∀ x ∈ Λ, ∀ y ∈ Λ, distance x y + mesh n ≤ η/k →
        b / (distance x y + mesh n) ≤ G x y := by
  obtain ⟨_,_,_,k₀,A,_,b,η,_,_,_,hk₀,hA,_,hb,hη,_,h⟩ :=
    grid_rows spin exit skel add dom small dir bump free hD hne hR hs hr hC tube
  refine ⟨k₀,A,b,η,hk₀,hA,hb,hη,?_⟩
  intro k hk
  have hk' := hk₀.trans_le hk
  have he : A / Real.sqrt k = A * Real.sqrt k / k := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hk').ne' hk'.ne', mul_assoc, ← sq, Real.sq_sqrt hk'.le]
  filter_upwards [h k hk, grid_periodic (frontier_compact hD) hne (grid_room hR hs).1] with n hn hg
  obtain ⟨hrow,hlow⟩ := hn
  refine ⟨?_,fun x _ y _ => hlow x y⟩
  intro z hz
  have hz' := (hg.layer z).mpr (Finset.mem_filter.mp hz).2
  rw [add_div, he, div_div, ← sq]
  refine le_trans ?_ (hrow z hz').1
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).le
  intro i _ hi
  have hi' : i ∉ active n s (frontier D) :=
    fun ha => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg.layer i).mp ha⟩)
  rw [masses_inactive hi', zero_mul]

/-- Fixed surface-net coordinates with the very same projected masses.
The lower bounds hold simultaneously for all coordinates of the net. -/
theorem grid_net_mass (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    {a c₀ : ℝ} (N : SurfaceNet (frontier D) a c₀) (hc : 0 < c₀) :
    0 < N.d ∧ ∀ᶠ n in atTop, ∀ i : Fin N.d,
      let m := masses (frontier D) s n
      let z := projection n s (frontier_compact hD)
      c₀ * a ^ 2 / 128 ≤ ∑ j, m j * N.b i (z j) ∧
      c₀ * a ^ 2 / 128 ≤ ∑ j, m j * N.b i (z j) ^ 2 := by
  refine ⟨Nat.pos_of_ne_zero fun h => hne.ne_empty (N.dim_zero_iff.mp h), ?_⟩
  exact N.eventually_mass_lower (I := fun n => Torus n s)
    (p := fun n => projection n s (frontier_compact hD)) (m := masses (frontier D) s) hc
    (fun g => (masses_weak hD (grid_room hR hs).1 g).2)

end QuarticField.Surface
end
