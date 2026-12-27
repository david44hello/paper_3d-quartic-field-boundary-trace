-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace Cut

variable {V : Type} [Fintype V] [DecidableEq V]
variable (J : V → V → ℝ) (h r l : V → ℝ) (j : V)

/-- Tilting in one coordinate changes only its linear coefficient. -/
theorem weight_addField (t : ℝ) (φ : V → ℝ) :
    weight J (addField h j t) r l φ = weight J h r l φ * Real.exp (t * φ j) := by
  simpa [centered] using (tilt_weight J h r l j t 0 φ).symm

theorem weight_dom {s t : ℝ} (ht : t ∈ Metric.ball s 1) (φ : V → ℝ) :
    weight J (addField h j t) r l φ ≤
      weight J (addField h j (s+1)) r l φ + weight J (addField h j (s-1)) r l φ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  simp only [weight_addField, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _ _ _).le
  rcases le_total 0 (φ j) with hpos | hneg
  · exact le_add_of_le_of_nonneg
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hpos)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hneg))

/-- Differentiate a polynomial moment before normalization. The two
nearby fields dominate the derivative even with unrestricted real spins. -/
theorem raw_deriv (hl : ∀ i, 0 < l i) (f : MvPolynomial V ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∫ φ, weight J (addField h j t) r l φ * MvPolynomial.eval φ f)
      (∫ φ, weight J (addField h j s) r l φ * (φ j * MvPolynomial.eval φ f)) s := by
  let W := fun t => weight J (addField h j t) r l
  let d := fun (t : ℝ) (φ : V → ℝ) => W t φ * (φ j * MvPolynomial.eval φ f)
  have hi (t : ℝ) : Integrable (d t) := by
    convert integrable_weight_mul_eval J (addField h j t) r l hl (MvPolynomial.X j * f) using 1
    funext φ
    rw [map_mul, MvPolynomial.eval_X]
  let bound := fun φ => |d (s+1) φ| + |d (s-1) φ|
  have hb : Integrable bound := (hi _).abs.add (hi _).abs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one)
    (F := fun t φ => W t φ * MvPolynomial.eval φ f) (F' := d) (bound := bound)
    (Eventually.of_forall fun t =>
      (integrable_weight_mul_eval J (addField h j t) r l hl f).aestronglyMeasurable)
    (integrable_weight_mul_eval J (addField h j s) r l hl f)
    (hi s).aestronglyMeasurable ?_ hb ?_).2
  · refine ae_of_all _ fun φ t ht => ?_
    have hw (v : ℝ) : 0 < W v φ := weight_pos _ _ _ _ _
    simp only [bound, d, Real.norm_eq_abs, abs_mul, abs_of_pos (hw _), ← add_mul]
    exact mul_le_mul_of_nonneg_right (weight_dom J h r l j ht φ) (by positivity)
  · refine ae_of_all _ fun φ t _ => ?_
    have ha : HasDerivAt (fun v : ℝ => v * φ j) (φ j) t := by
      simpa using (hasDerivAt_id' t).mul_const (φ j)
    simp only [W, d, weight_addField]
    convert (ha.exp.const_mul (weight J h r l φ)).mul_const (MvPolynomial.eval φ f) using 1
    ring

theorem mean_deriv (hl : ∀ i, 0 < l i) (i : V) (s : ℝ) :
    let q := gibbsMeasure J (addField h j s) r l
    HasDerivAt (fun t => spinMean (gibbsMeasure J (addField h j t) r l) i)
      ((∫ φ, φ j * φ i ∂q) - spinMean q j * spinMean q i) s := by
  have hd := raw_deriv J h r l j hl (MvPolynomial.X i) s
  have hz := raw_deriv J h r l j hl 1 s
  simp only [MvPolynomial.eval_X, map_one, mul_one] at hd hz
  have hn := (partitionFn_pos J (addField h j s) r l hl).ne'
  dsimp only
  simp only [spinMean, integral_gibbsMeasure _ _ _ _ hl, gibbsMean, partitionFn]
  convert hd.div hz hn using 1
  unfold partitionFn at hn
  field_simp

/-- Increase one coordinate of the source. The lower covariance bound in
the signed-field inequality is used along the entire interpolation. -/
theorem step_mean (hl : ∀ i, 0 < l i) (i : V)
    (hn : ∀ g : V → ℝ, ∀ u v : V, let μ := gibbsMeasure J g r l
      0 ≤ (∫ φ, φ u * φ v ∂μ) - spinMean μ u * spinMean μ v)
    {t : ℝ} (ht : 0 ≤ t) :
    spinMean (gibbsMeasure J h r l) i ≤
    spinMean (gibbsMeasure J (addField h j t) r l) i := by
  have he := mean_deriv J h r l j hl i
  have hm : Monotone (fun s => spinMean (gibbsMeasure J (addField h j s) r l) i) :=
    monotone_of_deriv_nonneg (fun s => (he s).differentiableAt) fun s => by
      rw [(he s).deriv]
      exact hn _ j i
  have h0 : addField h j 0 = h := by ext; simp [addField]
  simpa only [h0] using hm ht

theorem monotone_mean (hl : ∀ i, 0 < l i)
    (hn : ∀ g : V → ℝ, ∀ u v : V, let μ := gibbsMeasure J g r l
      0 ≤ (∫ φ, φ u * φ v ∂μ) - spinMean μ u * spinMean μ v)
    {f : V → ℝ} (hf : h ≤ f) (i : V) :
    spinMean (gibbsMeasure J h r l) i ≤ spinMean (gibbsMeasure J f r l) i := by
  let g (S : Finset V) (k : V) := if k ∈ S then f k else h k
  have aux (S : Finset V) : spinMean (gibbsMeasure J h r l) i ≤
      spinMean (gibbsMeasure J (g S) r l) i := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show g ∅ = h by ext; simp [g]]
    | @insert k S hk ih =>
      have eq : g (insert k S) = addField (g S) k (f k - h k) := by
        ext x
        by_cases hx : x = k
        · subst x; simp [g, hk, addField]
        simp [g, hx, addField]
      rw [eq]
      exact ih.trans (step_mean J _ r l k hl i hn (sub_nonneg.mpr (hf k)))
  simpa only [show g Finset.univ = f by ext; simp [g]] using aux Finset.univ

end Cut

end QuarticField
end
