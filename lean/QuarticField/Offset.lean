-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedDistance

@[expose] public section
noncomputable section
namespace QuarticField.Comparison
open Critical

variable {n s k : ℕ} {u z : Site} {i j : Torus n s}

/-- Centered integer coordinates in the chart based at the site z. -/
def offset {n s : ℕ} (z : Site) (i : Torus n s) : Site :=
  coord (i - wrap n s z)

theorem offset_injective (z : Site) : Function.Injective (offset (n := n) (s := s) z) := by
  intro i j h
  exact sub_left_inj.mp (coord_injective h)

theorem wrap_offset_add (z : Site) (i : Torus n s) :
    wrap n s (offset z i + z) = i := by
  have he : wrap n s (offset z i + z) = wrap n s (offset z i) + wrap n s z := by
    ext; simp [wrap]
  rw [he, offset, wrap_coord, sub_add_cancel]

theorem dist_offset_add (z : Site) (i : Torus n s) :
    dist (point n (offset z i + z)) (point n z) = ‖point n (offset z i)‖ := by
  rw [dist_eq_norm]
  congr 1
  ext; simp [point, mul_add]

/-- The sup norm on the physical lattice is a whole number of mesh steps. -/
theorem norm_point_radius (n : ℕ) (u : Site) :
    ‖point n u‖ = mesh n * (Geometry.radius u : ℝ) := by
  have he (a : Fin 3) : ‖point n u a‖ = mesh n * ((u a).natAbs : ℝ) := by
    have hz := congrArg (fun v : ℤ => (v : ℝ)) (Int.natCast_natAbs (u a))
    simp only [Int.cast_abs, Int.cast_natCast] at hz
    rw [hz, point, Real.norm_eq_abs, abs_mul, abs_of_pos (mesh_pos n)]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mesh_pos n).le (Nat.cast_nonneg _))]
    intro a
    rw [he]
    have ha := radius_le.mp (le_refl (Geometry.radius u)) a
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (mesh_pos n).le
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => (u a).natAbs)
    rw [Geometry.radius, ha, ← he]
    exact norm_le_pi_norm (point n u) a

private theorem offset_room (hn : mesh n ≤ 1/4) (hu : ‖point n u‖ ≤ 1/4) :
    2 * (Geometry.radius u + 1) < period n s := by
  have hs : (2 : ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
  rw [norm_point_radius] at hu
  have h : 2 * ((Geometry.radius u : ℝ) + 1) < (period n s : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
    rw [Geometry.mesh_period]
    linarith only [hn, hu, hs]
  exact_mod_cast h

theorem offset_wrap_eq_sub (hn : mesh n ≤ 1/4)
    (hdist : dist (point n u) (point n z) ≤ 1/4) :
    offset z (wrap n s u) = u - z := by
  rw [dist_eq_norm, show point n u - point n z = point n (u - z) by
    ext; simp [point, mul_sub]] at hdist
  have hroom := offset_room (s := s) hn hdist
  refine unroll (x := wrap n s u - wrap n s z) (u := u - z) ?_ (by omega)
  intro a
  simp [wrap]

theorem offset_wrap_le (hr : 8 * mesh k ≤ 1/4) (hn : mesh n ≤ 1/4)
    (hdist : dist (point n u) (point n z) ≤ mesh k) :
    ‖point n (offset z (wrap n s u))‖ ≤ mesh k := by
  rw [← dist_offset_add, offset_wrap_eq_sub hn (hdist.trans (by linarith only [hr])),
    sub_add_cancel]
  exact hdist

theorem offset_adj_iff (hr : 8 * mesh k ≤ 1/4) (hn : mesh n ≤ 1/4)
    (hi : ‖point n (offset z i)‖ ≤ 8 * mesh k) :
    adj i j ↔ adj (offset z i) (offset z j) := by
  have he : adj (i - wrap n s z) (j - wrap n s z) ↔ adj i j := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm i, add_comm j,
      PeriodicMass.neighbor_add]
  rw [← he]
  constructor
  · intro hij
    apply TorusChart.lift_edge (offset_room (s := s) hn (hi.trans hr))
    rwa [offset, wrap_coord]
  · intro hij
    simpa only [offset, wrap_coord] using TorusChart.edge (n := n) (s := s) hij

/-- A dyadic radius at level k spans an integral number of finer edges. -/
theorem mesh_steps (hk : k ≤ n) :
    mesh k = mesh n * ((2 ^ (n - k) : ℕ) : ℝ) := by
  push_cast
  unfold mesh
  rw [show n + 1 = k + 1 + (n - k) by omega, pow_add _ (k + 1) (n - k), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]

private theorem eight_steps (hk : k ≤ n) :
    8 * mesh k = mesh n * ((8 * 2 ^ (n - k) : ℕ) : ℝ) := by
  rw [mesh_steps hk]
  push_cast
  rw [mul_left_comm]

/-- No edge from the strict interior can skip the outermost row. -/
theorem offset_neighbor_le (hr : 8 * mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (hi : ‖point n (offset z i)‖ < 8 * mesh k) (hij : adj i j) :
    ‖point n (offset z j)‖ ≤ 8 * mesh k := by
  have hstep := radius_neighbor ((offset_adj_iff hr hn hi.le).mp hij)
  rw [norm_point_radius, eight_steps hk, mul_lt_mul_iff_right₀ (mesh_pos n),
    Nat.cast_lt] at hi
  rw [norm_point_radius, eight_steps hk, mul_le_mul_iff_right₀ (mesh_pos n), Nat.cast_le]
  exact hstep.trans hi

/-- The closed inner cube and its immediate neighbors miss the outer row. -/
theorem offset_neighbor_lt (hr : 8 * mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    (hi : ‖point n (offset z i)‖ ≤ mesh k) (hij : adj i j) :
    ‖point n (offset z j)‖ < 8 * mesh k := by
  have hlarge : ‖point n (offset z i)‖ ≤ 8 * mesh k := by linarith [mesh_pos k]
  have hstep := radius_neighbor ((offset_adj_iff hr hn hlarge).mp hij)
  rw [norm_point_radius, mesh_steps hk, mul_le_mul_iff_right₀ (mesh_pos n), Nat.cast_le] at hi
  rw [norm_point_radius, eight_steps hk, mul_lt_mul_iff_right₀ (mesh_pos n), Nat.cast_lt]
  have hp : 0 < (2 : ℕ) ^ (n - k) := by positivity
  omega

end QuarticField.Comparison
end
