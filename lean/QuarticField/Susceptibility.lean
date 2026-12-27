-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Characteristic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace ReferencePair
open Real Threshold PeriodicMass Inputs

theorem scaled_error (x B : ℝ) (hb : 0 < B) :
    |x^2 - B/2 * (1 - cos (2*(√B)⁻¹ * x))| ≤ (x^2)^2 / B := by
  have hh := mul_le_mul_of_nonneg_left (square_error ((√B)⁻¹*x)) hb.le
  have hr : 0 < √B := sqrt_pos.mpr hb
  rw [mul_pow, inv_pow, sq_sqrt hb.le, ← mul_assoc 2] at hh
  have habs (u : ℝ) : B * |u| = |B*u| := by rw [abs_mul, abs_of_pos hb]
  rw [habs] at hh
  have ht : (√B)^4 = B^2 := by rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, sq_sqrt hb.le]
  rw [mul_pow (√B)⁻¹ x 4, inv_pow, ht] at hh
  have h1 (a : ℝ) : B * (B⁻¹ * x^2 - a/2) = x^2 - B/2*a := by field_simp
  rw [h1] at hh
  exact hh.trans_eq (by field_simp)

theorem diff_error (p : Parameters) (m B M : ℝ) (hb : 0 < B)
    (n s : ℕ) (hi : MemLp (fun φ => PeriodicMass.average s n φ ^ 2) 2 (torus p s n m).toMeasure)
    (hm : (∫ φ, (PeriodicMass.average s n φ ^ 2)^2 ∂(torus p s n m).toMeasure) ≤ M) :
    |spatialSecond p m n s - B/2 *
      (∫ φ, diffTest (√B)⁻¹ s n φ ∂(torus p s n m).toMeasure)| ≤ M / B := by
  let μ := (torus p s n m).toMeasure
  have ht : Integrable (diffTest (√B)⁻¹ s n) μ := by
    refine Integrable.of_bound (diff_meas _ _ _).aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    have hx := diff_range (√B)⁻¹ s n x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  rw [Critical.spatial_eq]
  simp_rw [Critical.torus_mean]
  rw [← integral_const_mul, ← integral_sub (hi.integrable (by norm_num)) (ht.const_mul _)]
  have he := norm_integral_le_of_norm_le (hi.integrable_sq.div_const B)
    (f := fun φ => PeriodicMass.average s n φ^2 - B/2 * diffTest (√B)⁻¹ s n φ)
    (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact scaled_error _ _ hb)
  rw [Real.norm_eq_abs,integral_div] at he
  exact he.trans (div_le_div_of_nonneg_right hm hb.le)

/-- A scalar continuation proof of convergence of the second moment
at fixed reference side. No tightness of a distribution space is used. -/
theorem fixed_scalar {p : Parameters} (h : Bound p) (four : Lebowitz)
    (hw : ConstantModes p) : fixedLimits p := by
  intro m
  filter_upwards [scalar_limit h hw] with j hj
  obtain ⟨M,hM⟩ := moment_fourth h four m (refIndex j)
  refine cauchy_of_caps (M := M) ?_
  intro B hb
  obtain ⟨z,hz⟩ := hj (√B)⁻¹ m
  refine ⟨_,(hz.const_mul (B/2)).cauchySeq,?_⟩
  filter_upwards [hM] with n hn
  exact diff_error _ _ _ _ hb _ _ hn.1 hn.2

/-- The susceptibility and mass-limit conclusions of Theorem 7.1,
from the named spin, cube, critical and large-mass estimates alone. -/
theorem susceptibility_ray {p : Parameters} (hz : ZhaoEstimates p) (hc : CriticalScales p)
    (spin : SpinInequalities) (pair : PairInequalities) (four : Lebowitz)
    (add : AddBonds) (field : EnlargeMean) (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p) (hw : ConstantModes p) :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
    hotMasses p = Set.Ioi (criticalMass p) ∧
    Tendsto (adjusted p) atTop (𝓝 (criticalMass p)) := by
  have h := Infrared.all_masses pair add dom small dir bump
  exact criterion hz (comparison pair p) (fixed_scalar h four hw) h.finite
    (Critical.inner_cube spin pair add field hc)
    (fun a => Eventually.of_forall fun _ => h.diagonal pair a _)
    (fun a => Eventually.of_forall fun _ => moment_fourth h four a _)

end ReferencePair

end QuarticField
end
