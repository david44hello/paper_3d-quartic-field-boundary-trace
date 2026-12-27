-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine
public import QuarticField.Recentering

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Real

/-- Separate the one-dimensional Fourier and contour inputs from the
three-dimensional integration and the sum over translates. -/
structure Integrated : Prop where
  integral : ∀ n z, green n z = ∫ t in Ioi (0:ℝ), exp (-t) * kernel n t z
  measurable : ∀ n z, IntegrableOn (fun t => exp (-t) * kernel n t z) (Ioi (0:ℝ))
  near : ∃ C : ℝ, 0 < C ∧ ∀ n z,
    (∫ t in Ioi (0:ℝ), |exp (-t) * kernel n t z|) * (‖point n z‖ + mesh n) ≤ C
  far : ∃ C : ℝ, 0 < C ∧ ∀ n z (t : ℝ), 0 < t →
    |exp (-t) * kernel n t z| * ‖point n z‖^5 ≤ C * (exp (-t) * (t+1))
  scaling : ∀ (t : ℝ), 0 < t → ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ (i : ℕ → ℤ) (x : ℝ),
    Tendsto (fun j => mesh (σ j) * i j) atTop (𝓝 x) →
      Tendsto (fun j => line (σ j) t (i j)) atTop (𝓝 (continuousLine t x))

def integrand (t : ℝ) := exp (-t) * (t+1)

theorem integrand_int : IntegrableOn integrand (Ioi (0:ℝ)) := by
  have h1 := integrableOn_rpow_mul_exp_neg_rpow
    (s := 1) (p := 1) (by norm_num) (by norm_num)
  have h0 := integrableOn_rpow_mul_exp_neg_rpow
    (s := 0) (p := 1) (by norm_num) (by norm_num)
  simp only [Real.rpow_one,Real.rpow_zero,one_mul] at h0 h1
  have eq : integrand = (fun t : ℝ => t * exp (-t)) + (fun t => exp (-t)) := by
    funext t; simp only [integrand,Pi.add_apply]; ring
  rw [eq]
  exact h1.add h0

theorem Integrated.near_bound (h : Integrated) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z, |green n z| * (‖point n z‖ + mesh n) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.near
  refine ⟨C,hC,fun n z => ?_⟩
  rw [h.integral]
  exact (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs
    (add_nonneg (norm_nonneg _) (mesh_pos _).le)).trans (hb n z)

theorem Integrated.far_bound (h : Integrated) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z, |green n z| * ‖point n z‖^5 ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.far
  let B := ∫ t in Ioi (0:ℝ), C * integrand t
  refine ⟨|B|+1,by positivity,fun n z => ?_⟩
  rw [h.integral]
  refine (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (by positivity)).trans ?_
  rw [← integral_mul_const]
  refine (setIntegral_mono_on ((h.measurable n z).abs.mul_const _) (integrand_int.const_mul C)
    measurableSet_Ioi (fun t ht => hb n z t ht)).trans ?_
  exact (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)

theorem Integrated.point_limit (h : Integrated) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop)
    {z : ℕ → Site} {x : Space} (hx : 0 < ‖x‖)
    (hz : Tendsto (fun j => point (σ j) (z j)) atTop (𝓝 x)) :
    Tendsto (fun j => green (σ j) (z j)) atTop (𝓝 (potential x)) := by
  obtain ⟨C,hC,hb⟩ := h.far
  simp_rw [h.integral,potential]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C * integrand t / (‖x‖/2)^5)
    (Eventually.of_forall fun j => (h.measurable (σ j) (z j)).aestronglyMeasurable)
    ?_ ((integrand_int.const_mul C).div_const _) ?_
  · filter_upwards [hz.norm.eventually (lt_mem_nhds (half_lt_self hx))] with j hj
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj.le 5)
      (abs_nonneg _)).trans (hb _ _ _ ht)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    refine Tendsto.const_mul _ ?_
    exact tendsto_finsetProd _ fun i _ => h.scaling t ht σ hs (fun j => z j i) (x i)
      (tendsto_pi_nhds.mp hz i)

theorem point_approx (x : Space) :
    Tendsto (fun n => point n (Recenter.offset n x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Cut.mesh_small
    (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact Recenter.close n x)

end Heat

end QuarticField
end
