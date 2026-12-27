-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic MvPolynomial
namespace Affine

variable {I : Type} [Fintype I]
variable (J : I → I → ℝ) (h r l g m : I → ℝ)

def W (t : ℝ) := weight J (move h g t) (move r m t) l

def law (t : ℝ) := gibbsMeasure J (move h g t) (move r m t) l

def slope : MvPolynomial I ℝ := ∑ i, (C (g i) * X i - C (m i / 2) * X i^2)

theorem shift (t : ℝ) (φ : I → ℝ) :
    W J h r l g m t φ = weight J h r l φ * Real.exp (t * eval φ (slope g m)) := by
  unfold W weight logWeight
  rw [← Real.exp_add]
  congr 1
  simp only [slope, map_sum, map_sub, map_mul, eval_C, map_pow, eval_X, Finset.mul_sum]
  conv_rhs => rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold move; ring

theorem dominates {s t : ℝ} (ht : t ∈ Metric.ball s 1) (φ : I → ℝ) :
    W J h r l g m t φ ≤ W J h r l g m (s+1) φ + W J h r l g m (s-1) φ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  simp only [shift, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _ _ _).le
  rcases le_total 0 (eval φ (slope g m)) with hpos | hneg
  · exact le_add_of_le_of_nonneg
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hpos)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hneg))

theorem moment_deriv (hl : ∀ i, 0 < l i) (f : MvPolynomial I ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∫ φ, W J h r l g m t φ * eval φ f)
      (∫ φ, W J h r l g m s φ * (eval φ (slope g m) * eval φ f)) s := by
  let d (t : ℝ) (φ : I → ℝ) := W J h r l g m t φ * (eval φ (slope g m) * eval φ f)
  have hi (t : ℝ) : Integrable (d t) := by
    convert integrable_weight_mul_eval J (move h g t) (move r m t) l hl (slope g m * f) using 1
    funext φ
    rw [map_mul]; rfl
  let bound := fun φ => |d (s+1) φ| + |d (s-1) φ|
  have hb : Integrable bound := (hi _).abs.add (hi _).abs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one)
    (F := fun t φ => W J h r l g m t φ * eval φ f) (F' := d) (bound := bound)
    (Eventually.of_forall fun t =>
      (integrable_weight_mul_eval J (move h g t) (move r m t) l hl f).aestronglyMeasurable)
    (integrable_weight_mul_eval _ _ _ _ hl f) (hi s).aestronglyMeasurable ?_ hb ?_).2
  · refine ae_of_all _ fun φ t ht => ?_
    have hw (v : ℝ) : 0 < W J h r l g m v φ := weight_pos _ _ _ _ _
    simp only [bound, d, Real.norm_eq_abs, abs_mul, abs_of_pos (hw _), ← add_mul]
    exact mul_le_mul_of_nonneg_right (dominates J h r l g m ht φ) (by positivity)
  · refine ae_of_all _ fun φ t _ => ?_
    have ha : HasDerivAt (fun v : ℝ => v * eval φ (slope g m)) (eval φ (slope g m)) t :=
      hasDerivAt_mul_const _
    simp only [d, shift]
    convert (ha.exp.const_mul (weight J h r l φ)).mul_const (eval φ f) using 1
    ring

/-- Differentiation along a simultaneous change of fields and masses. -/
theorem response (hl : ∀ i, 0 < l i) (f : MvPolynomial I ℝ) (s : ℝ) :
    let μ := law J h r l g m s
    HasDerivAt (fun t => ∫ φ, eval φ f ∂law J h r l g m t)
      ((∫ φ, eval φ (slope g m) * eval φ f ∂μ) -
        (∫ φ, eval φ (slope g m) ∂μ) * (∫ φ, eval φ f ∂μ)) s := by
  have hd := moment_deriv J h r l g m hl f s
  have hz := moment_deriv J h r l g m hl 1 s
  simp only [map_one, mul_one] at hz
  have hn := (partitionFn_pos J (move h g s) (move r m s) l hl).ne'
  dsimp only
  simp only [law, integral_gibbsMeasure _ _ _ _ hl, gibbsMean, partitionFn]
  unfold W at hd hz
  convert hd.div hz hn using 1
  unfold partitionFn at hn
  field_simp

/-- A polynomial tilt decomposed by sites. This also covers signed
directions and simultaneous changes at all the sites of a patch. -/
theorem sum_response (hl : ∀ i, 0 < l i) (f : MvPolynomial I ℝ) (s : ℝ)
    (b : I → ℝ) (F : I → MvPolynomial I ℝ)
    (hs : ∀ φ : I → ℝ, eval φ (slope g m) = ∑ i, b i * eval φ (F i)) :
    let μ := law J h r l g m s
    HasDerivAt (fun t => ∫ φ, eval φ f ∂law J h r l g m t)
      (∑ i, b i * ((∫ φ, eval φ (F i) * eval φ f ∂μ) -
        (∫ φ, eval φ (F i) ∂μ) * (∫ φ, eval φ f ∂μ))) s := by
  let μ := law J h r l g m s
  have h1 (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun φ => b i * eval φ (F i)) μ :=
    (integrable_eval J (move h g s) (move r m s) l hl (F i)).const_mul _
  have h2 (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun φ => b i * eval φ (F i) * eval φ f) μ := by
    simpa only [μ, law, map_mul, mul_assoc] using
      (integrable_eval J (move h g s) (move r m s) l hl (F i * f)).const_mul (b i)
  refine (response J h r l g m hl f s).congr_deriv ?_
  simp_rw [hs]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ h2, integral_finsetSum _ h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [μ, mul_assoc, integral_const_mul, mul_sub]

end Affine

end QuarticField
end
