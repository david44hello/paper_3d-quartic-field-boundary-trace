-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Tests
open scoped ContDiff

/-! ### Unit smears -/

/-- The explicit normalized bump at `z`, with support the closed ball of radius `r`. -/
def unitBump (z : Space) (r : ℝ) (hr : 0 < r) : Test :=
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, fun _ _ => trivial⟩

theorem tsupport_unitBump (z : Space) (r : ℝ) (hr : 0 < r) :
    tsupport (unitBump z r hr) = Metric.closedBall z r :=
  ContDiffBump.tsupport_normed_eq (μ := (volume : Measure Space))
    (⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump z)

theorem unitSmear_unitBump (z : Space) (r : ℝ) (hr : 0 < r) : UnitSmear (unitBump z r hr) :=
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  ⟨fun x => b.nonneg_normed x, b.integral_normed⟩

/-- The explicit bump is strictly positive at its centre. -/
theorem unitBump_centre_pos (z : Space) (r : ℝ) (hr : 0 < r) : 0 < unitBump z r hr z := by
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact div_pos (b.pos_of_mem_ball (Metric.mem_ball_self hr)) b.integral_pos

theorem unitBump_ne_zero (z : Space) (r : ℝ) (hr : 0 < r) : unitBump z r hr ≠ 0 := by
  intro h
  have hz := unitBump_centre_pos z r hr
  rw [h] at hz
  exact lt_irrefl (0 : ℝ) hz

/-- Every unit smear is a nonzero test. -/
theorem unitSmear_ne_zero {f : Test} (hf : UnitSmear f) : f ≠ 0 := by
  rintro rfl
  have h : (∫ _ : Space, (0 : ℝ)) = 1 := hf.2
  simp at h

/-- A small explicit bump around any point of an open set. -/
theorem exists_unitBump_mem {U : Set Space} (ho : IsOpen U) {z : Space} (hz : z ∈ U) :
    ∃ (r : ℝ) (hr : 0 < r), unitBump z r hr ∈ regionTests U := by
  obtain ⟨r, hr, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  exact ⟨r, hr, (tsupport_unitBump z r hr).subset.trans hU⟩

theorem exists_unit {U : Set Space} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ f ∈ regionTests U, UnitSmear f := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, h⟩ := exists_unitBump_mem ho hz
  exact ⟨unitBump z r hr, h, unitSmear_unitBump z r hr⟩

/-! ### Countable uniformly dense families -/

/-- Restriction of a test to a set, as a continuous function. -/
def restrict (K : Set Space) (f : Test) : C(K, ℝ) :=
  ⟨fun x => f x.val, f.continuous.comp continuous_subtypeVal⟩

/-- For each compact `K`, a sequence of tests supported in `K` which is uniformly
dense, on all of space, among the tests supported in `K`. -/
theorem dense_compact {K : Set Space} (hK : IsCompact K) :
    ∃ a : ℕ → Test, (∀ k, a k ∈ regionTests K) ∧
      ∀ g ∈ regionTests K, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x, |a k x - g x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : Set C(K, ℝ) := restrict K '' regionTests K
  have h0 : (0 : Test) ∈ regionTests K := by
    change tsupport (0 : Space → ℝ) ⊆ K
    simp
  have : Nonempty R := ⟨⟨restrict K 0, 0, h0, rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq R
  have sel (k : ℕ) : ∃ f ∈ regionTests K, restrict K f = (d k).val := (d k).property
  choose a ha eq using sel
  refine ⟨a, ha, fun g hg ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hd.exists_dist_lt (⟨restrict K g, g, hg, rfl⟩ : R) hε
  refine ⟨k, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h : dist (restrict K g) (restrict K (a k)) < ε := by
      rw [eq k]
      exact hk
    rw [← Real.dist_eq, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := restrict K g) (g := restrict K (a k))
      ⟨x, hx⟩).trans_lt h
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (ha k h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hg h), sub_zero, abs_zero]
    exact hε

/-- One countable family works simultaneously for every set `S`, uniformly on space. -/
theorem dense_all : ∃ f : ℕ → Test, ∀ S : Set Space, DenseOnSurface S f := by
  choose a ha hd using fun N : ℕ => dense_compact (isCompact_closedBall (0 : Space) (N : ℝ))
  refine ⟨fun n => a n.unpair.1 n.unpair.2, fun S g => ?_⟩
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport g) from
    g.hasCompactSupport).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hg : g ∈ regionTests (Metric.closedBall 0 (N : ℝ)) :=
    hr.trans (Metric.closedBall_subset_closedBall hN)
  refine ⟨Metric.closedBall 0 (N : ℝ), isCompact_closedBall _ _, hg, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hd N g hg ε hε
  refine ⟨Nat.pair N k, ?_, fun x _ => ?_⟩
  · simp only [Nat.unpair_pair]
    exact ha N k
  · simpa only [Nat.unpair_pair] using hk x

theorem dense (S : Set Space) : ∃ f, DenseOnSurface S f := by
  obtain ⟨f, hf⟩ := dense_all
  exact ⟨f, hf S⟩

end Tests

end QuarticField
end
