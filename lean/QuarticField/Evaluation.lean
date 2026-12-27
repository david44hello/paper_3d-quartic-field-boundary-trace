-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Evaluation

open Function Topology
open scoped ENNReal ContDiff

/-- Apply the one-dimensional fundamental theorem along a coordinate
line through x. The target can itself be a space of multilinear maps. -/
theorem slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space → F} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (x : Space) (i : Fin 3) :
    ‖u x‖ₑ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ u (update x i t)‖ₑ := by
  have hd : ContDiff ℝ 1 (u ∘ update x i) := hu.comp (by convert contDiff_update 1 x i)
  have hs := hc.comp_isClosedEmbedding (isClosedEmbedding_update x i)
  have ht := HasCompactSupport.eNorm_le_lintegral_Ici_deriv hd hs (x i)
  simp only [Function.comp_apply, update_eq_self] at ht
  refine ht.trans (lintegral_mono' Measure.restrict_le_self fun y => ?_)
  rw [fderiv_comp_deriv _ (hu.differentiable one_ne_zero).differentiableAt
    (hasDerivAt_update x i y).differentiableAt]
  exact (ContinuousLinearMap.le_opENorm _ _).trans (by simp [deriv_update, Pi.eNorm_single])

theorem slice_deriv {u : Space → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (j : ℕ) (x : Space) (i : Fin 3) :
    ‖iteratedFDeriv ℝ j u x‖ₑ ≤
      ∫⁻ t : ℝ, ‖iteratedFDeriv ℝ (j+1) u (update x i t)‖ₑ := by
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ j u) := hu.iteratedFDeriv_right (by simp)
  have h := slice hd (hc.iteratedFDeriv j) x i
  simpa only [← ofReal_norm, norm_fderiv_iteratedFDeriv] using h

/-- Three applications, once on each axis. Tonelli identifies the
successive line integrals with volume on the product space. -/
theorem point_le {u : Space → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (x : Space) : ‖u x‖ₑ ≤ ∫⁻ y, ‖iteratedFDeriv ℝ 3 u y‖ₑ := by
  have h : Measurable (fun y => ‖iteratedFDeriv ℝ 3 u y‖ₑ) :=
    (hu.continuous_iteratedFDeriv (by simp)).eNorm.measurable
  have h0 : ‖u x‖ₑ = ‖iteratedFDeriv ℝ 0 u x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  rw [h0, volume_pi, lintegral_eq_lmarginal_univ x,
    show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
    lmarginal_insert _ h (by decide)]
  refine (slice_deriv hu hc 0 x 0).trans (lintegral_mono fun t => ?_)
  rw [lmarginal_insert _ h (by decide)]
  refine (slice_deriv hu hc 1 (update x 0 t) 1).trans (lintegral_mono fun v => ?_)
  rw [lmarginal_singleton]
  exact slice_deriv hu hc 2 (update (update x 0 t) 1 v) 2

def cost (K : Set Space) := ((volume K) ^ (1/2 : ℝ)).toReal

theorem cost_nn (K : Set Space) : 0 ≤ cost K := ENNReal.toReal_nonneg

theorem local_bound {u : Space → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    {K : Set Space} (hk : IsCompact K) (hs : tsupport u ⊆ K) (x : Space) :
    |u x| ≤ cost K * (eLpNorm (iteratedFDeriv ℝ 3 u) 2 volume).toReal := by
  let f := iteratedFDeriv ℝ 3 u
  have hf : Continuous f := hu.continuous_iteratedFDeriv (by simp)
  have h2 : MemLp f 2 volume := hf.memLp_of_hasCompactSupport (hc.iteratedFDeriv _)
  have he : K.indicator f = f := Set.indicator_eq_self.mpr
    ((support_iteratedFDeriv_subset _).trans hs)
  have h : ‖u x‖ₑ ≤ eLpNorm f 1 (volume.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet.nullMeasurableSet, he,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact point_le hu hc x
  have ht := h.trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    hf.aestronglyMeasurable)
  norm_num [Measure.restrict_apply_univ] at ht
  have hm := ht.trans (mul_le_mul_of_nonneg_right
    (eLpNorm_mono_measure (p := 2) f Measure.restrict_le_self) (by positivity))
  have hb : volume K ≠ ⊤ := hk.measure_lt_top.ne
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top h2.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb)) hm
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, mul_comm] at hh
  exact hh

theorem jet_diff (f g : Test) :
    (eLpNorm (iteratedFDeriv ℝ 3 (⇑f - ⇑g)) 2 volume).toReal ≤ dist (jet f) (jet g) := by
  let j : Fin 4 := 3
  have hf : ⇑(jet f j) =ᵐ[volume] iteratedFDeriv ℝ 3 f := MemLp.coeFn_toLp _
  have hg : ⇑(jet g j) =ᵐ[volume] iteratedFDeriv ℝ 3 g := MemLp.coeFn_toLp _
  have h : ⇑((jet f - jet g) j) =ᵐ[volume] iteratedFDeriv ℝ 3 (⇑f - ⇑g) := by
    rw [Pi.sub_apply, iteratedFDeriv_sub (f.contDiff.of_le (by simp)) (g.contDiff.of_le (by simp))]
    exact (Lp.coeFn_sub _ _).trans (hf.sub hg)
  rw [← eLpNorm_congr_ae h, ← Lp.norm_def, dist_eq_norm]
  exact norm_le_pi_norm _ j

theorem test_bound {K : Set Space} (hk : IsCompact K)
    (f : Test) (hf : f ∈ regionTests K) (g : Test) (hg : g ∈ regionTests K) (x : Space) :
    |f x - g x| ≤ cost K * dist (jet f) (jet g) := by
  have hs : tsupport (⇑f - ⇑g) ⊆ K := (tsupport_sub _ _).trans (union_subset hf hg)
  exact (local_bound (f.contDiff.sub g.contDiff) (f.hasCompactSupport.sub g.hasCompactSupport)
    hk hs x).trans (mul_le_mul_of_nonneg_left (jet_diff f g) (cost_nn K))

theorem test_point {K : Set Space} (hk : IsCompact K)
    (f : Test) (hf : f ∈ regionTests K) (x : Space) :
    |f x| ≤ cost K * sobolev3 f := by
  have he : ⇑(jet f 3) =ᵐ[volume] iteratedFDeriv ℝ 3 f := MemLp.coeFn_toLp _
  refine (local_bound f.contDiff f.hasCompactSupport hk hf x).trans
    (mul_le_mul_of_nonneg_left ?_ (cost_nn K))
  rw [← eLpNorm_congr_ae he, ← Lp.norm_def]
  exact norm_le_pi_norm _ 3

end Evaluation

end QuarticField
end
