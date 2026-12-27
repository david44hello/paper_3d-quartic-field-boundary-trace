-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Bump

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open PeriodicMass Threshold

namespace Inputs

end Inputs

namespace Bump
open Real
variable {p : Parameters}

theorem exp_controls (x : ℝ) : x^2 ≤ 4*(exp x + exp (-x)) := by
  have aux {y : ℝ} (hy : 0 ≤ y) : y^2 ≤ 4*exp y := by
    have he : y/2 ≤ exp (y/2) := by linarith [add_one_le_exp (y/2)]
    have h := pow_le_pow_left₀ (by positivity) he 2
    rw [sq (exp _), ← exp_add, add_halves] at h
    linarith
  rcases le_total 0 x with h|h
  · linarith only [aux h,exp_pos (-x)]
  · linarith only [aux (neg_nonneg.mpr h),exp_pos x]

theorem bound (hw : Inputs.ChartMoments p) (m : ℝ) (s : ℕ) {f : Test}
    (hf : tsupport f ⊆ chart s) :
    ∃ B : ℝ, ∀ᶠ n in atTop, (∫ φ, (torusField n s φ f)^2 ∂(torus p s n m).toMeasure) ≤ B := by
  obtain ⟨B,h⟩ := hw m s f hf
  refine ⟨8*B, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hi,hj,hi',hj'⟩ := hn
  let X := fun φ => torusField n s φ f
  have ht : Integrable (fun φ => 4*(exp (X φ)+exp (-X φ))) (torus p s n m).toMeasure :=
    (hi.add hj).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ht
    (ae_of_all _ fun φ => exp_controls (X φ))).trans ?_
  rw [integral_const_mul, integral_add hi hj]
  linarith only [hi',hj']

theorem project_test (p : Parameters) (m : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {f : Test} (hp : Plateau f) :
    ((1/4:ℝ)^3)^2 * spatialSecond p m n s ≤
      ∫ φ, (torusField n s φ f)^2 ∂(torus p s n m).toMeasure := by
  obtain ⟨S,hS⟩ := Evaluation.sites_finite n (show IsCompact (tsupport f) from f.hasCompactSupport)
  have hs (z : Site) (hz : f (point n z) ≠ 0) := hS z (subset_tsupport f hz)
  let u := fun i : ↥S => (fun j => (i.val j : ZMod (period n s)))
  let w := fun i : ↥S => mesh n^3 * f (point n i.val)
  have hm : (1/4 : ℝ)^3 ≤ ∑ i, w i := by
    simp only [w, ← Finset.mul_sum, Finset.sum_coe_sort S (fun z => f (point n z))]
    exact mass_lower hp hn hs
  have he (φ) : torusField n s φ f = linear w u φ := by
    rw [torusField, tsum_eq_sum (s := S) (fun z hz => by
      have h0 : f (point n z) = 0 := by_contra fun h => hz (hs z h)
      rw [h0,zero_mul]), Finset.mul_sum, ← Finset.sum_coe_sort]
    unfold linear
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  simp_rw [he]
  have hg : 0 ≤ spatialSecond p m n s := div_nonneg (PeriodicMass.nonneg p s n m) (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hm 2) hg).trans
    (projection p m w u)

/-- Zero mode of Lemma 3.1. This proof uses translation averaging
instead of a diagonalization of the covariance matrix. -/
theorem zero_mode (hw : Inputs.ChartMoments p) : finiteSides p := by
  intro m s
  obtain ⟨f, hp⟩ := exists_plateau
  have hchart : tsupport f ⊆ chart s := by
    have hs : (2:ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
    exact hp.2.1.trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨B,hb⟩ := bound hw m s hchart
  refine ⟨B / ((1/4:ℝ)^3)^2 * (side s : ℝ)^3, ?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with n hn h1
  have hs : 0 < (side s : ℝ) := by unfold side; positivity
  exact (div_le_iff₀ (pow_pos hs _)).mp
    ((le_div_iff₀' (by norm_num : (0:ℝ) < ((1/4:ℝ)^3)^2)).mpr
      ((project_test p m s h1 hp).trans hn))

end Bump

end QuarticField
end
