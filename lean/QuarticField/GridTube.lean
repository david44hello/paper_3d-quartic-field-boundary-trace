-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TubeBalls
public import QuarticField.AreaLower

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical
namespace QuarticField.Surface
open QuarticField.Geometry Infrared

variable {n s : ℕ} {D S : Set Space}

/-- Maximum-norm distance from the canonical lift to the surface. -/
def gridDistance (S : Set Space) (s n : ℕ) (x : Torus n s) : ℝ :=
  Metric.infDist (position n s x) S

def gridRho (S : Set Space) (s n : ℕ) (x : Torus n s) : ℝ :=
  min 1 (gridDistance S s n x + mesh n)

/-- The canonical representative is itself a valid witness in every tube. -/
theorem grid_proximity (hS : IsCompact S) (hne : S.Nonempty) (s n : ℕ) (δ : ℝ) :
    TubeProximity S (gridDistance S s n) δ := by
  intro x _
  obtain ⟨p, hp, he⟩ := hS.exists_infDist_eq_dist hne (position n s x)
  exact ⟨Critical.coord x, Critical.wrap_coord x, p, hp, he.symm.le⟩

/-- The tube volume estimate holds at all meshes in the chart. -/
theorem grid_tubes (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (inside : frontier D ⊆ QuarticField.chart s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, TubeBound (gridDistance (frontier D) s n) C := by
  have hS := hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨A, hA, area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨c, δ, hc, hδ, lower⟩ := AreaLower.surface_lower_bounded hD
  obtain ⟨C, hC, ht⟩ := uniform_tubes s hS inside hA area hc hδ lower
  exact ⟨C, hC, fun n => ht n _ (grid_proximity hS hne s n δ)⟩

/-- The weighted ball premise for the pinned collar, with no remaining
area, projection, covering or lattice counting hypotheses. -/
theorem weighted_balls_grid (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (inside : frontier D ⊆ QuarticField.chart s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (y : Torus n s) (r : ℝ), mesh n ≤ r → r ≤ R s →
      ballMass (weight (gridRho (frontier D) s n)) (fun x => distance y x + mesh n) r ≤
        B * r ^ 2 := by
  have hS := hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨A, hA, area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨c, δ, hc, hδ, lower⟩ := AreaLower.surface_lower_bounded hD
  exact weighted_balls_of_area hS inside hA area hc hδ lower
    (Eventually.of_forall fun n => grid_proximity hS hne s n δ)
    (Eventually.of_forall fun _ _ => Metric.infDist_nonneg)
    (Eventually.of_forall fun _ _ => rfl)

end QuarticField.Surface
end
