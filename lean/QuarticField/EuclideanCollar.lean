-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridBarrier
public import QuarticField.GridTube

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical
namespace QuarticField.Surface

variable {n s : ℕ} {S : Set Space} {τ R₀ : ℝ}

theorem euclideanDist_eq_sqrt (x y : Space) :
    euclideanDist x y = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  rw [euclideanDist, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change dist (x i) (y i) ^ 2 = _
  rw [Real.dist_eq, sq_abs]

/-- The canonical lift is a candidate. A lift costing less than the chart
margin must itself be canonical, even if the infimum is not attained. -/
theorem periodicSurfaceDistance_compare (hS : IsCompact S) (hne : S.Nonempty)
    (room : Metric.thickening τ S ⊆ QuarticField.chart s) (i : Torus n s) :
    min τ (euclideanTo S (gridPoint i)) ≤ periodicSurfaceDistance S i ∧
      periodicSurfaceDistance S i ≤ euclideanTo S (gridPoint i) := by
  obtain ⟨p,hp,he⟩ := euclidean_attained hS hne (gridPoint i)
  constructor
  · refine le_csInf ⟨_, Critical.coord i, Critical.wrap_coord i, p, hp, rfl⟩ ?_
    rintro _ ⟨k,hk,q,hq,rfl⟩
    rw [← euclideanDist_eq_sqrt]
    rcases lt_or_ge (euclideanDist (point n k) q) τ with ht | ht
    · have hmem := room (Metric.mem_thickening_iff.mpr
        ⟨q,hq,(euclidean_compare _ _).1.trans_lt ht⟩)
      have hz : gridPoint i = point n k := by
        rw [gridPoint, ← hk, Infrared.position_wrap hmem]
      rw [← hz]
      exact (min_le_right _ _).trans (euclidean_le hq _)
    · exact (min_le_left _ _).trans ht
  · refine csInf_le ⟨0, ?_⟩ ⟨Critical.coord i, Critical.wrap_coord i, p, hp, ?_⟩
    · rintro _ ⟨_,_,_,_,rfl⟩
      exact Real.sqrt_nonneg _
    · exact he.trans (euclideanDist_eq_sqrt _ _)

/-- Apply the same chart margin to every point in the sharing test. -/
theorem periodicPointDistance_compare (room : Metric.thickening τ S ⊆ QuarticField.chart s)
    {p : Space} (hp : p ∈ S) (i : Torus n s) :
    min τ (euclideanDist (gridPoint i) p) ≤ periodicSurfaceDistance {p} i ∧
      periodicSurfaceDistance {p} i ≤ euclideanDist (gridPoint i) p := by
  have hroom : Metric.thickening τ {p} ⊆ QuarticField.chart s := by
    intro x hx
    obtain ⟨q,hq,hd⟩ := Metric.mem_thickening_iff.mp hx
    exact room (Metric.mem_thickening_iff.mpr ⟨q, singleton_subset_iff.mpr hp hq, hd⟩)
  have h := periodicSurfaceDistance_compare isCompact_singleton (singleton_nonempty p) hroom i
  obtain ⟨q,hq,he⟩ := euclidean_attained isCompact_singleton (singleton_nonempty p) (gridPoint i)
  rw [mem_singleton_iff.mp hq] at he
  rwa [he] at h

/-- The radius in the Euclidean collar includes one mesh step before capping. -/
def periodicRho (S : Set Space) (i : Torus n s) : ℝ :=
  min 1 (periodicSurfaceDistance S i + mesh n)

/-- With unit clearance only the regularized distances need agree at
distant sites. The two uncapped distances may differ there. -/
theorem periodicRho_eq (hS : IsCompact S) (hne : S.Nonempty)
    (room : Metric.thickening 1 S ⊆ QuarticField.chart s) (i : Torus n s) :
    periodicRho S i = min 1 (euclideanTo S (gridPoint i) + mesh n) := by
  obtain ⟨hl,hu⟩ := periodicSurfaceDistance_compare hS hne room i
  refine le_antisymm (min_le_min le_rfl (add_le_add hu le_rfl)) (le_min (min_le_left _ _) ?_)
  rcases min_le_iff.mp hl with h | h
  · exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_right (mesh_pos n).le))
  · exact (min_le_right _ _).trans (add_le_add h le_rfl)

theorem grid_unit_room (hR : S ⊆ Metric.closedBall (0 : Space) R₀)
    (hs : 8 * (R₀ + 1) < (side s : ℝ)) :
    Metric.thickening 1 S ⊆ QuarticField.chart s := by
  intro x hx
  obtain ⟨q,hq,hd⟩ := Metric.mem_thickening_iff.mp hx
  exact Metric.mem_ball.mpr ((dist_triangle x q 0).trans_lt
    (by linarith [Metric.mem_closedBall.mp (hR hq), Nat.cast_nonneg (α := ℝ) (side s)]))

/-- The auxiliary maximum-norm radius is the smaller one. -/
theorem periodicRho_compare (hS : IsCompact S) (hne : S.Nonempty)
    (room : Metric.thickening 1 S ⊆ QuarticField.chart s) (i : Torus n s) :
    gridRho S s n i ≤ periodicRho S i ∧ periodicRho S i ≤ 2 * gridRho S s n i := by
  rw [periodicRho_eq hS hne room]
  obtain ⟨hl,hu⟩ := surface_distance_compare hS hne (gridPoint i)
  change gridDistance S s n i ≤ euclideanTo S (gridPoint i) at hl
  change euclideanTo S (gridPoint i) ≤ 2 * gridDistance S s n i at hu
  unfold gridRho
  refine ⟨min_le_min le_rfl (add_le_add hl le_rfl), ?_⟩
  rcases le_total 1 (gridDistance S s n i + mesh n) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith only [hu, mesh_pos n])

/-- Change both radii in the collar bound, keeping the kernel and the
constant fixed. The negative exponent decreases the summands. -/
theorem periodic_collar_of_grid {p : Parameters} {m : Torus n s → ℝ} {U : ℝ}
    (spin : Inputs.PairInequalities) (hS : IsCompact S) (hne : S.Nonempty)
    (room : Metric.thickening 1 S ⊆ QuarticField.chart s) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, weight (gridRho S s n) x * dirichlet p m x u) ≤ U * gridRho S s n u)
    (u : Torus n s) :
    (∑ x, dirichlet p m u x * (mesh n ^ 3 * periodicRho S x ^ (-(3/4 : ℝ)))) ≤
      U * periodicRho S u := by
  have hle (i : Torus n s) := (periodicRho_compare hS hne room i).1
  refine le_trans ?_ ((collar u).trans (mul_le_mul_of_nonneg_left (hle u) hU))
  refine Finset.sum_le_sum fun x _ => ?_
  rw [dirichlet_symm p m u x, mul_comm (dirichlet p m x u)]
  have hx : 0 < gridRho S s n x :=
    lt_min zero_lt_one (add_pos_of_nonneg_of_pos Metric.infDist_nonneg (mesh_pos n))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx (hle x) (by norm_num))
      (pow_pos (mesh_pos n) 3).le) (dirichlet_nn spin p m x u)

end QuarticField.Surface
end
