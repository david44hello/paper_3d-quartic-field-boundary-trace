-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical Topology
namespace QuarticField

namespace EventualHull
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If all functionals in the dual unit ball have small deficit, the
open ε-neighborhood of the convex hull contains p. The zero functional
ensures nonemptiness even in dimension zero. -/
theorem near_hull {s : Set E} {p : E} {ε : ℝ} (hε : 0 < ε)
    (tests : ∀ F : E →L[ℝ] ℝ, ‖F‖ ≤ 1 → ∃ x ∈ s, F p ≤ F x + ε / 2) :
    ∃ y ∈ convexHull ℝ s, ‖p - y‖ < ε := by
  have hp : p ∈ convexHull ℝ s + Metric.ball (0 : E) ε := by
    by_contra hn
    obtain ⟨L, hsep⟩ := geometric_hahn_banach_open_point
      ((convex_convexHull ℝ s).add (convex_ball 0 ε)) (IsOpen.add_left Metric.isOpen_ball) hn
    have hL : L ≠ 0 := by
      obtain ⟨x, hx, _⟩ := tests 0 (by simp)
      have h := hsep (x + 0) (Set.add_mem_add (subset_convexHull ℝ s hx)
        (Metric.mem_ball_self hε))
      intro he
      simp [he] at h
    let F : E →L[ℝ] ℝ := ‖L‖⁻¹ • L
    have hF : ‖F‖ = 1 := by
      rw [show F = ‖L‖⁻¹ • L from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]
    obtain ⟨x, hx, hfx⟩ := tests F hF.le
    have small (v : E) (hv : ‖v‖ < 1) : F v < 1/2 := by
      have hb : ε • v ∈ Metric.ball (0 : E) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε hv
      have hstep : F (x + ε • v) < F p :=
        mul_lt_mul_of_pos_left
          (hsep _ (Set.add_mem_add (subset_convexHull ℝ s hx) hb))
          (inv_pos.mpr (norm_pos_iff.mpr hL))
      rw [map_add, map_smul, smul_eq_mul] at hstep
      apply lt_of_mul_lt_mul_left _ hε.le
      linarith only [hstep, hfx]
    obtain ⟨v, hv, hbig⟩ := F.exists_lt_apply_of_lt_opNorm
      (show (1:ℝ)/2 < ‖F‖ by rw [hF]; norm_num)
    rw [Real.norm_eq_abs] at hbig
    have hneg := small (-v) (by rwa [norm_neg])
    rw [map_neg] at hneg
    exact (not_lt.mpr (abs_le.mpr ⟨by linarith only [hneg], (small v hv).le⟩)) hbig
  obtain ⟨y, hy, v, hv, rfl⟩ := Set.mem_add.mp hp
  refine ⟨y, hy, ?_⟩
  simpa [Metric.mem_ball] using hv

/-- A finite cover in the dual gives a common threshold for all
directions. The same witness x works throughout a ball around its
center because the vectors p - x are uniformly bounded. -/
theorem uniform_tests [FiniteDimensional ℝ E] (S : ℕ → Set E) (p : E) {M : ℝ}
    (bound : ∀ n, ∀ x ∈ S n, ‖x‖ ≤ M)
    (tests : ∀ F : E →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ x ∈ S n, F p ≤ F x + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ F : E →L[ℝ] ℝ, ‖F‖ ≤ 1 → ∃ x ∈ S n, F p ≤ F x + ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt (half_pos hε) (‖p‖ + M)
  have hc := isCompact_closedBall (0 : E →L[ℝ] ℝ) 1
  obtain ⟨T, _, hT, cover⟩ := hc.finite_cover_balls hδ
  have hall : ∀ᶠ n in atTop, ∀ G ∈ T, ∃ x ∈ S n, G p ≤ G x + ε / 2 :=
    (eventually_all_finite hT).mpr fun G _ => tests G _ (half_pos hε)
  filter_upwards [hall] with n hn
  intro F hF
  have hmem : F ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨G, hG⟩ := Set.mem_iUnion.mp (cover hmem)
  obtain ⟨hGT, hnear⟩ := Set.mem_iUnion.mp hG
  obtain ⟨x, hx, htest⟩ := hn G hGT
  refine ⟨x, hx, ?_⟩
  have hd : ‖F - G‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hnear).le
  have hb : ‖p - x‖ ≤ ‖p‖ + M :=
    (norm_sub_le p x).trans (add_le_add_right (bound n x hx) _)
  have herr : (F - G) (p - x) ≤ δ * (‖p‖ + M) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((F - G).le_opNorm _).trans (mul_le_mul hd hb (norm_nonneg _) hδ.le)
  change F (p - x) - G (p - x) ≤ δ * (‖p‖ + M) at herr
  rw [map_sub, map_sub] at herr
  rw [mul_comm] at hsmall
  linarith only [herr, hsmall, htest]

/-- Coordinates of a functional on the finite product with its sup norm. -/
theorem coefficients {m : ℕ} (F : (Fin m → ℝ) →L[ℝ] ℝ) :
    ∃ a : Fin m → ℝ, ∀ x : Fin m → ℝ, (∑ i, a i * x i) = F x := by
  refine ⟨fun i => F (Pi.single i 1), fun x => ?_⟩
  calc
    _ = ∑ i, F (Pi.single i (x i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    _ = F x := by rw [← map_sum, Finset.univ_sum_single]

end EventualHull

/-- Directionwise eventual support inequalities for uniformly bounded
sets imply eventual approximation inside the actual convex hull. -/
theorem eventual_hull {m : ℕ} (S : ℕ → Set (Fin m → ℝ)) (p : Fin m → ℝ) {M : ℝ}
    (bound : ∀ n, ∀ x ∈ S n, ‖x‖ ≤ M)
    (tests : ∀ a : Fin m → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ x ∈ S n, (∑ i, a i * p i) ≤ (∑ i, a i * x i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ y ∈ convexHull ℝ (S n), ‖p - y‖ < ε := by
  intro ε hε
  have h (F : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ n in atTop, ∃ x ∈ S n, F p ≤ F x + r := by
    obtain ⟨a, ha⟩ := EventualHull.coefficients F
    simpa only [ha] using tests a r hr
  filter_upwards [EventualHull.uniform_tests S p bound h (half_pos hε)] with n hn
  exact EventualHull.near_hull hε hn

end QuarticField
end
