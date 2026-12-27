-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridBumps
public import QuarticField.SurfaceNet
public import QuarticField.SoftHessian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.NetCover
open GridSurface PinGradient

variable {D S : Set Space} {n s : ℕ} {r c₀ R η k b₀ : ℝ}

section Coordinates
variable (hS : IsCompact S) (N : SurfaceNet S r c₀) (s n : ℕ)

/-- Evaluate the net tests at the nearest surface points of the observed sites. -/
def bump (i : Fin N.d) (x : Fixed (masses S s n)) : ℝ :=
  N.b i (projection n s hS x.val)

theorem bump_unit (i : Fin N.d) (x : Fixed (masses S s n)) :
    bump hS N s n i x ∈ Icc (0 : ℝ) 1 :=
  ⟨N.nonneg i _, N.le_one i _⟩

theorem bump_mul_eq_zero {i j : Fin N.d} (hij : i ≠ j) (x : Fixed (masses S s n)) :
    bump hS N s n i x * bump hS N s n j x = 0 :=
  N.mul_eq_zero hij _

theorem bump_disjoint {i j : Fin N.d} (hij : i ≠ j) :
    Disjoint (Function.support (bump hS N s n i)) (Function.support (bump hS N s n j)) :=
  Set.disjoint_left.mpr fun x hx hy => mul_ne_zero hx hy (bump_mul_eq_zero hS N s n hij x)

/-- Coefficients of the linear coordinate appearing in the fibre equations. -/
def coeff (i : Fin N.d) (x : Fixed (masses S s n)) : ℝ :=
  masses S s n x.val * bump hS N s n i x

theorem coeff_support (i : Fin N.d) :
    Function.support (coeff hS N s n i) = Function.support (bump hS N s n i) := by
  ext x
  simp [Function.mem_support, coeff, x.property]

theorem coeff_disjoint {i j : Fin N.d} (hij : i ≠ j) :
    Disjoint (Function.support (coeff hS N s n i)) (Function.support (coeff hS N s n j)) := by
  rw [coeff_support, coeff_support]
  exact bump_disjoint hS N s n hij

/-- A mass-weighted linear observation on the nonzero sites. -/
def coordinate (i : Fin N.d) : (Fixed (masses S s n) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ x, coeff hS N s n i x * v x
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem coordinate_apply (i : Fin N.d) (v : Fixed (masses S s n) → ℝ) :
    coordinate hS N s n i v =
      ∑ x : Fixed (masses S s n), masses S s n x.val * bump hS N s n i x * v x := rfl

theorem coordinate_off_diag {i j : Fin N.d} (hij : i ≠ j) :
    coordinate hS N s n i (bump hS N s n j) = 0 := by
  rw [coordinate_apply]
  exact Finset.sum_eq_zero fun x _ => by
    rw [mul_assoc, bump_mul_eq_zero hS N s n hij x, mul_zero]

theorem coordinate_diag (i : Fin N.d) :
    coordinate hS N s n i (bump hS N s n i) =
      ∑ x : Fixed (masses S s n), masses S s n x.val * bump hS N s n i x ^ 2 := by
  rw [coordinate_apply]
  simp only [sq, mul_assoc]

end Coordinates

/-- Restricting to nonzero masses leaves the weighted moments unchanged. -/
theorem sum_pow (hS : IsCompact S) (N : SurfaceNet S r c₀) (s n : ℕ) (i : Fin N.d) (p : ℕ) :
    (∑ x : Fixed (masses S s n), masses S s n x.val * bump hS N s n i x ^ p) =
      ∑ x, masses S s n x * N.b i (projection n s hS x) ^ p :=
  (NoisyResponse.sum_onPins (masses S s n)
    (fun x => masses S s n x * N.b i (projection n s hS x) ^ p)
    (fun x hx => by rw [hx, zero_mul])).symm

/-- The inner area bound persists for all the squared projected tests
simultaneously, by weak convergence of the projected masses. -/
theorem eventually_sq_lower (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (hc : 0 < c₀) (N : SurfaceNet (frontier D) r c₀) :
    ∀ᶠ n in atTop, ∀ i : Fin N.d, c₀ * r ^ 2 / 128 ≤
      ∑ x : Fixed (masses (frontier D) s n), masses (frontier D) s n x.val *
        bump (frontier_compact hD) N s n i x ^ 2 := by
  have h := N.eventually_mass_lower (I := fun n => Torus n s) (l := atTop)
    (p := fun n => projection n s (frontier_compact hD)) (m := masses (frontier D) s)
    hc (fun g => (masses_weak hD hs g).2)
  filter_upwards [h] with n hn
  intro i
  rw [sum_pow]
  exact (hn i).2

theorem eventually_sq_pos (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (hc : 0 < c₀) (N : SurfaceNet (frontier D) r c₀) :
    ∀ᶠ n in atTop, ∀ i : Fin N.d, 0 <
      ∑ x : Fixed (masses (frontier D) s n), masses (frontier D) s n x.val *
        bump (frontier_compact hD) N s n i x ^ 2 := by
  have hr := N.pos
  filter_upwards [eventually_sq_lower hD hs hc N] with n hn
  exact fun i => lt_of_lt_of_le (by positivity) (hn i)

/-- Testing a putative linear relation with each bump leaves a single
coefficient times its strictly positive diagonal entry. -/
theorem eventually_independent (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (hc : 0 < c₀) (N : SurfaceNet (frontier D) r c₀) :
    ∀ᶠ n in atTop, LinearIndependent ℝ (coordinate (frontier_compact hD) N s n) := by
  filter_upwards [eventually_sq_pos hD hs hc N] with n hn
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have he := LinearMap.congr_fun hg (bump (frontier_compact hD) N s n i)
  rw [LinearMap.sum_apply, LinearMap.zero_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at he
  · rw [LinearMap.smul_apply, smul_eq_mul, coordinate_diag] at he
    exact (mul_eq_zero.mp he).resolve_right (hn i).ne'
  · intro j _ hji
    rw [LinearMap.smul_apply, coordinate_off_diag _ _ _ _ hji, smul_zero]

/-- Convert the short-range lower estimate into the constant required
for a single Hessian row. -/
theorem pair_lower {x y : Torus n s} {g : ℝ} (hb : 0 ≤ b₀)
    (hxy : Geometry.distance x y + mesh n ≤ η / k)
    (h : b₀ / (Geometry.distance x y + mesh n) ≤ g) :
    b₀ / η * k ≤ g := by
  have hp : 0 < Geometry.distance x y + mesh n :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mesh_pos n)
  rw [div_mul_eq_mul_div, ← div_div_eq_mul_div]
  exact (div_le_div_of_nonneg_left hb hp hxy).trans h

/-- A fixed surface net gives an actual soft cover on the nonzero sites.
The range of `G` is only tested on pairs in the short-range regime. -/
theorem eventually_cover (hD : BoundedDomain D)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R) (hs : 8 * (R + 1) < (side s : ℝ))
    (hη : 0 < η) (hk : 0 < k) (hb : 0 ≤ b₀)
    (N : SurfaceNet (frontier D) (η / (20 * k)) c₀)
    {G : ∀ n, Torus n s → Torus n s → ℝ}
    (lower : ∀ᶠ n in atTop, ∀ x y : Torus n s, Geometry.distance x y + mesh n ≤ η / k →
      b₀ / (Geometry.distance x y + mesh n) ≤ G n x y) :
    ∀ᶠ n in atTop, SoftHessian.Cover (masses (frontier D) s n) (G n) k
      ((c₀ / 64) * η ^ 2 / 800) (b₀ / η) (bump (frontier_compact hD) N s n) := by
  have harea (i : Fin N.d) : c₀ / 64 * (η / (20 * k)) ^ 2 ≤
      ∫ p, N.b i p ∂surfaceMeasure (frontier D) :=
    le_trans (le_of_eq (by ring)) (N.integral_lower i)
  have hbumps := GridBumps.eventually_bumps hD hR hs hη hk N.c N.b
    (fun i p => ⟨N.nonneg i p, N.le_one i p⟩) N.cover (fun _ _ h => N.near h) harea
  filter_upwards [hbumps, lower] with n hn hl
  refine ⟨bump_unit _ _ _ _, fun x => ?_⟩
  obtain ⟨i, hm, hnear⟩ := hn x.val x.property
  refine ⟨i, ?_, fun y hy => ?_⟩
  · have he := sum_pow (frontier_compact hD) N s n i 1
    simp only [pow_one] at he
    exact hm.trans_eq he.symm
  · have hxy := hnear y.val y.property hy
    exact pair_lower hb hxy (hl _ _ hxy)

/-- Specialization to the periodic pair kernel, with the coordinates
written out on the fixed sites. This uses the short-range estimate at
the given value of `k` and the projected weak limit for the same net. -/
theorem torus_cover (p : Parameters) (hD : BoundedDomain D)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R) (hs : 8 * (R + 1) < (side s : ℝ))
    (hη : 0 < η) (hk : 0 < k) (hb : 0 ≤ b₀) (hc : 0 < c₀)
    (N : SurfaceNet (frontier D) (η / (20 * k)) c₀)
    (lower : ∀ᶠ n in atTop, ∀ x y : Torus n s, Geometry.distance x y + mesh n ≤ η / k →
      b₀ / (Geometry.distance x y + mesh n) ≤
        Surface.torusPair p (masses (frontier D) s n) k x y) :
    ∀ᶠ n in atTop,
      let m := masses (frontier D) s n
      let b := fun (i : Fin N.d) (x : Fixed m) => N.b i (projection n s (frontier_compact hD) x.val)
      SoftHessian.Cover m (Surface.torusPair p m k) k ((c₀ / 64) * η ^ 2 / 800) (b₀ / η) b ∧
        (∀ i j, i ≠ j → ∀ x, b i x * b j x = 0) ∧
        (∀ i, 0 < ∑ x : Fixed m, m x.val * b i x ^ 2) := by
  have hchart : frontier D ⊆ chart s :=
    hR.trans (Metric.closedBall_subset_ball (by
      linarith [(Nat.cast_nonneg (side s) : (0 : ℝ) ≤ _)]))
  filter_upwards [eventually_cover (G := fun n => Surface.torusPair p (masses (frontier D) s n) k)
    hD hR hs hη hk hb N lower, eventually_sq_pos hD hchart hc N] with n cover pos
  exact ⟨cover, fun _ _ hij x => N.mul_eq_zero hij (projection n s (frontier_compact hD) x.val), pos⟩

end QuarticField.NetCover
end
