-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

/-!
# Recovery of the torus spins

* `spinTest n x`: a smooth test equal to one at `point n x`, zero at sup distance `mesh n / 2` or more.
* `spinTest_point`: on lattice points this test is the indicator of the site `x`.
* `recover`: a measurable map on fields which is a left inverse of `torusField n s`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.RecoverSpin

/-- Distinct sites are at sup distance at least one mesh. -/
theorem mesh_le_dist (n : ℕ) {x y : Site} (h : y ≠ x) :
    mesh n ≤ dist (point n y) (point n x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hint : (1 : ℝ) ≤ |(y i : ℝ) - x i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  calc mesh n ≤ mesh n * |(y i : ℝ) - x i| := le_mul_of_one_le_right (mesh_pos n).le hint
    _ = dist (point n y i) (point n x i) := by
      rw [Real.dist_eq, point, point, ← mul_sub, abs_mul, abs_of_pos (mesh_pos n)]
    _ ≤ _ := dist_le_pi_dist _ _ i

/-- The bump at the physical point of `x` with outer radius half a mesh. -/
def spinBump (n : ℕ) (x : Site) : ContDiffBump (point n x) :=
  ⟨mesh n / 4, mesh n / 2, by linarith [mesh_pos n], by linarith [mesh_pos n]⟩

def spinTest (n : ℕ) (x : Site) : Test :=
  ⟨spinBump n x, (spinBump n x).contDiff, (spinBump n x).hasCompactSupport, fun _ _ => trivial⟩

theorem spinTest_point (n : ℕ) (x y : Site) :
    spinTest n x (point n y) = if y = x then 1 else 0 := by
  change spinBump n x (point n y) = _
  split_ifs with h
  · subst h
    exact (spinBump n y).one_of_mem_closedBall
      (Metric.mem_closedBall_self (spinBump n y).rIn_pos.le)
  · refine (spinBump n x).zero_of_le_dist ?_
    change mesh n / 2 ≤ _
    linarith [mesh_le_dist n h, mesh_pos n]

/-- The integer representative of a torus site with coordinates in `[0, period n s)`. -/
def representative {n s : ℕ} (x : Torus n s) : Site := fun i => ((x i).val : ℤ)

theorem representative_cast {n s : ℕ} (x : Torus n s) :
    (fun i => ((representative x i : ℤ) : ZMod (period n s))) = x := by
  funext i
  simp [representative]

/-- One test evaluation recovers one spin, up to the cell volume. -/
theorem torusField_spinTest (n s : ℕ) (φ : Torus n s → ℝ) (x : Torus n s) :
    torusField n s φ (spinTest n (representative x)) = mesh n ^ 3 * φ x := by
  unfold torusField
  rw [tsum_eq_single (representative x) fun y hy => by
    rw [spinTest_point, ite_eq_right hy, zero_mul]]
  rw [spinTest_point, ite_eq_left rfl, one_mul, representative_cast]

theorem recover (n s : ℕ) : ∃ R : Field → (Torus n s → ℝ), Measurable R ∧
    ∀ φ, R (torusField n s φ) = φ := by
  refine ⟨fun X x => X (spinTest n (representative x)) / mesh n ^ 3, ?_, fun φ => ?_⟩
  · exact Measurable.of_eval fun x => (measurable_pi_apply _).div_const _
  · funext x
    change torusField n s φ (spinTest n (representative x)) / mesh n ^ 3 = φ x
    rw [torusField_spinTest, mul_div_cancel_left₀ _ (pow_pos (mesh_pos n) 3).ne']

end QuarticField.RecoverSpin
end
