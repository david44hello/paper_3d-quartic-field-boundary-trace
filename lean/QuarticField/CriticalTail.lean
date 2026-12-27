-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open Cut LatticeGibbs.Quartic Real ProbabilityTheory
variable {V : Type} [Fintype V] [DecidableEq V]
variable {J : V → V → ℝ} {a l b C : ℝ}

/-- The centered Chernoff bound at any positive threshold. -/
theorem deviation (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    (h : V → ℝ) (i : V) {d : ℝ} (hd0 : 0 < d) :
    let μ := volumeLaw J h a l b
    μ.real {φ | d ≤ φ i - spinMean μ i} ≤ exp (-(d^2 * (a * √a)) / (2 * secondConstant l C)) := by
  let μ := volumeLaw J h a l b
  let v := spinMean μ i
  let g := centered i v
  let M := secondConstant l C
  let t := d * (a * √a) / M
  have hM : 0 < M := constant_pos _ _
  have ht : 0 < t := by unfold t; positivity
  have hp : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  have hm : Integrable (fun φ : V → ℝ => φ i) μ := by
    simpa only [pow_one, μ, volumeLaw] using integrable_coord_pow J h (fun _ => 6*a+a^3*b) (fun _ => l*a^3)
      (fun _ => mul_pos hl (pow_pos ha _)) i 1
  have hz : (∫ φ, g φ ∂μ) = 0 := by
    unfold g centered
    rw [integral_sub hm (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hfull : interior (integrableExpSet g μ) = univ :=
    tilt_all _ _ _ _ i (fun _ => mul_pos hl (pow_pos ha _)) v
  obtain ⟨u, _, hu⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hz
    (by rw [hfull]; exact subset_univ _)
  have hd : iteratedDeriv 2 (cgf g μ) u ≤ M / (a * √a) := by
    have heq := tilt_variance J h (fun _ => 6*a+a^3*b) (fun _ => l*a^3) i
      (fun _ => mul_pos hl (pow_pos ha _)) u v
    exact heq.trans_le ((comp.domination (addField h i u) i).trans
      (max_second ha ha1 hl hc hb sym nn row i))
  refine (measure_ge_le_exp_cgf (X := g) (μ := μ) (d) ht.le
    (tilt_integrable _ _ _ _ i (fun _ => mul_pos hl (pow_pos ha _)) t v)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [hu]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (sq_nonneg t)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  change -t * (d) + M / (a * √a) * t^2 / 2 ≤ -(d^2 * (a * √a)) / (2*M)
  have hr := Real.sqrt_pos.mpr ha
  unfold t
  apply le_of_eq
  field_simp
  norm_num

def scale (a : ℝ) := a ^ (-(1/4 : ℝ))

theorem exponent (ha : 0 < a) : threshold a ^ 2 * (a * √a) = scale a := by
  rw [threshold, scale, sqrt_eq_rpow, ← rpow_mul_natCast ha.le,
    show a * a ^ (1/2 : ℝ) = a ^ (1 + 1/2 : ℝ) by rw [rpow_add ha, rpow_one],
    ← rpow_add ha]
  norm_num

theorem critical_site (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b) (i : V) :
    let μ := volumeLaw J 0 a l b
    μ.real {φ | threshold a < |φ i|} ≤ 2 * exp (-scale a / (2 * secondConstant l C)) := by
  let μ := volumeLaw J 0 a l b
  have hp : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  have hz : spinMean μ i = 0 := by
    have h := flip_mean J 0 b ha hl i
    rw [neg_zero] at h
    exact eq_zero_of_neg_eq h.symm
  let A := {φ : V → ℝ | threshold a < φ i}
  let B := {φ : V → ℝ | threshold a < -φ i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply i)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply i).neg
  have heq : μ.real B = μ.real A := by
    rw [← integral_indicator_one hA, ← integral_indicator_one hB]
    have hf : (fun φ => A.indicator (1 : (V → ℝ) → ℝ) (-φ)) =
        B.indicator (1 : (V → ℝ) → ℝ) := by
      ext φ; simp [A, B, Set.indicator]
    rw [← hf]
    simpa only [neg_zero] using flip_expect J 0 b ha hl (A.indicator 1)
  have h : μ.real A ≤ exp (-scale a / (2 * secondConstant l C)) := by
    have ht := deviation ha ha1 hl hc hb sym nn row comp 0 i
      (rpow_pos_of_pos ha (-(7/8 : ℝ)))
    change μ.real {φ | threshold a ≤ φ i - spinMean μ i} ≤
      exp (-(threshold a^2 * (a * √a)) / (2 * secondConstant l C)) at ht
    rw [hz, exponent ha] at ht
    refine (measureReal_mono ?_).trans ht
    intro φ hφ
    exact (show threshold a < φ i from hφ).le.trans_eq (sub_zero _).symm
  have hs : {φ : V → ℝ | threshold a < |φ i|} ⊆ A ∪ B := by
    intro φ hx
    change threshold a < |φ i| at hx
    simpa [A, B, abs_eq_max_neg, lt_max_iff] using hx
  rw [two_mul]
  exact (measureReal_mono (μ := μ) hs).trans
    ((measureReal_union_le A B).trans (add_le_add h (heq.trans_le h)))

theorem critical_bad (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b) (S : Finset V) :
    let μ := volumeLaw J 0 a l b
    μ.real (⋃ i ∈ S, {φ | threshold a < |φ i|}) ≤
      2 * S.card * exp (-scale a / (2 * secondConstant l C)) := by
  have hp : IsProbabilityMeasure (volumeLaw J 0 a l b) :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  dsimp only
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => critical_site ha ha1 hl hc hb sym nn row comp i).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring

end Critical

end QuarticField
end
