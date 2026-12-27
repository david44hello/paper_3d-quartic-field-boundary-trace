-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridTrace
public import QuarticField.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.GridBumps
open GridSurface
open Infrared (position)

variable {D S : Set Space} {n s d : ℕ} {R r c η k : ℝ}

/-- A periodic displacement is no longer than the displacement of any
chosen lifts, up to the conversion from the maximum norm to Euclidean distance. -/
theorem distance_le (x y : Torus n s) :
    Geometry.distance x y + mesh n ≤
      2 * (dist (position n s x) (position n s y) + mesh n) := by
  have ha := mesh_pos n
  rcases lt_or_ge (dist (position n s x) (position n s y)) ((side s : ℝ) / 2) with h | h
  · have hchart : point n (Critical.coord x - Critical.coord y) ∈ chart s := by
      rw [chart, Metric.mem_ball, dist_zero_right, Recenter.sub, ← dist_eq_norm]
      exact h
    have he : Critical.wrap n s (Critical.coord x - Critical.coord y) = x - y := by
      ext j
      simp [Critical.wrap, Critical.coord]
    have hc := Infrared.position_wrap hchart
    rw [he] at hc
    have hr : mesh n * (Infrared.radius x y : ℝ) ≤ dist (position n s x) (position n s y) := by
      change mesh n * (Geometry.radius (Critical.coord (x - y)) : ℝ) ≤ _
      rw [hc, position, position, dist_eq_norm, ← Recenter.sub]
      exact Recenter.radius n _
    have hd := Infrared.distance_rad x y
    rw [Infrared.rad, Geometry.extent, mul_add, mul_one] at hd
    linarith only [hr, hd]
  · have hd : Geometry.distance x y ≤ 2 * ((side s : ℝ) / 2) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, (Geometry.sq_bound x y).trans ?_⟩
      nlinarith [sq_nonneg ((side s : ℝ) / 2)]
    linarith only [h, hd, ha]

/-- The constant ambient test reads the total weight of the projected bump. -/
theorem bump_limit (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) (f : Test)
    (hb : ∀ p ∈ frontier D, f p ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∑ y, masses (frontier D) s n y *
      f (projection n s (frontier_compact hD) y)) atTop
        (𝓝 (∫ p, f p ∂surfaceMeasure (frontier D))) := by
  have lim := weighted_weak hD hs (b := f) (B := 1)
    (fun p hp => by rw [abs_of_nonneg (hb p hp).1]; exact (hb p hp).2)
    (ae_of_all _ fun _ => f.continuous.continuousWithinAt) (1 : C(Space, ℝ))
  simpa only [SharpEnergy.atoms_eval, one_apply, mul_one, one_mul] using lim

/-- A single mesh threshold suffices for every bump in the finite list. -/
theorem eventually_mass (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (b : Fin d → Test) (hb : ∀ i p, b i p ∈ Icc (0 : ℝ) 1)
    (harea : ∀ i, c * r ^ 2 ≤ ∫ p, b i p ∂surfaceMeasure (frontier D)) :
    ∀ᶠ n in atTop, ∀ i, c * r ^ 2 / 2 ≤
      ∑ y, masses (frontier D) s n y * b i (projection n s (frontier_compact hD) y) := by
  apply eventually_all.mpr
  intro i
  by_cases hpos : 0 < c * r ^ 2
  · have hlt := (half_lt_self hpos).trans_le (harea i)
    exact ((bump_limit hD hs (b i) (fun p _ => hb i p)).eventually
      (lt_mem_nhds hlt)).mono fun _ h => h.le
  · exact Eventually.of_forall fun n => le_trans (by linarith : c * r ^ 2 / 2 ≤ 0)
      (Finset.sum_nonneg fun y _ => mul_nonneg (masses_nonneg _ _ _ _) (hb i _).1)

/-- The chosen center is within `r` of the projection of `x`. Any projected
point in the bump is within `r / 4` of that center. -/
theorem bump_distance (hS : IsCompact S) (ha : mesh n ≤ r) {q : Space} {x y : Torus n s}
    (hx : masses S s n x ≠ 0) (hy : masses S s n y ≠ 0)
    (hqx : dist (projection n s hS x) q ≤ r)
    (hqy : dist (projection n s hS y) q ≤ r / 4) :
    Geometry.distance x y + mesh n ≤ 20 * r := by
  have hx' : x ∈ active n s S := by
    by_contra h
    exact hx (masses_inactive h)
  have hy' : y ∈ active n s S := by
    by_contra h
    exact hy (masses_inactive h)
  have dx : dist (position n s x) q ≤ 2 * mesh n + r :=
    (dist_triangle _ (projection n s hS x) _).trans (add_le_add (projection_spec hS hx').2 hqx)
  have dy : dist (position n s y) q ≤ 2 * mesh n + r / 4 :=
    (dist_triangle _ (projection n s hS y) _).trans (add_le_add (projection_spec hS hy').2 hqy)
  have hxy := dist_triangle (position n s x) q (position n s y)
  rw [dist_comm q] at hxy
  exact (distance_le x y).trans (by linarith only [hxy, dx, dy, ha, mesh_pos n])

/-- For each fixed scale, every nonzero site has a bump with the prescribed
discrete mass bound within the short-range pair estimate. The covering centers
only enter through the covering and support inequalities. -/
theorem eventually_bumps (hD : BoundedDomain D)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R) (hs : 8 * (R + 1) < (side s : ℝ))
    (hη : 0 < η) (hk : 0 < k) (q : Fin d → Space) (b : Fin d → Test)
    (hb : ∀ i p, b i p ∈ Icc (0 : ℝ) 1)
    (cover : ∀ p ∈ frontier D, ∃ i, dist p (q i) ≤ η / (20 * k))
    (supp : ∀ i p, b i p ≠ 0 → dist p (q i) ≤ η / (20 * k) / 4)
    (area : ∀ i, c * (η / (20 * k)) ^ 2 ≤ ∫ p, b i p ∂surfaceMeasure (frontier D)) :
    ∀ᶠ n in atTop, ∀ x : Torus n s, masses (frontier D) s n x ≠ 0 →
      ∃ i : Fin d,
        (c * η ^ 2 / 800) / k ^ 2 ≤
          (∑ y, masses (frontier D) s n y * b i (projection n s (frontier_compact hD) y)) ∧
        ∀ y : Torus n s, masses (frontier D) s n y ≠ 0 →
          b i (projection n s (frontier_compact hD) y) ≠ 0 →
          Geometry.distance x y + mesh n ≤ η / k := by
  have hchart : frontier D ⊆ chart s := hR.trans (Metric.closedBall_subset_ball (by
    linarith [(Nat.cast_nonneg (side s) : (0 : ℝ) ≤ _)]))
  let r := η / (20 * k)
  have hr : 0 < r := by unfold r; positivity
  have hm : (c * η ^ 2 / 800) / k ^ 2 = c * r ^ 2 / 2 := by
    unfold r
    field_simp
    ring
  have hd : 20 * r = η / k := by unfold r; ring
  filter_upwards [eventually_mass hD hchart b hb area,
    Cut.mesh_small.eventually_lt_const hr] with n hn ha
  intro x hx
  have hx' : x ∈ active n s (frontier D) := by
    by_contra h
    exact hx (masses_inactive h)
  obtain ⟨i, hi⟩ := cover _ (projection_spec (frontier_compact hD) hx').1
  refine ⟨i, hm.trans_le (hn i), ?_⟩
  intro y hy hby
  exact (bump_distance (frontier_compact hD) ha.le hx hy hi (supp i _ hby)).trans_eq hd

end QuarticField.GridBumps
end
