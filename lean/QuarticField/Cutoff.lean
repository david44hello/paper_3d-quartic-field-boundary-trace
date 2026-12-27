-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Tilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open LatticeGibbs.Quartic Real ProbabilityTheory

variable {V : Type} [Fintype V] [DecidableEq V]
variable {J : V → V → ℝ} {a l b C : ℝ}

def rate (l C : ℝ) := gap l ^ 2 / (2 * secondConstant l C)

theorem rate_pos (hl : 0 < l) (C : ℝ) : 0 < rate l C :=
  div_pos (pow_pos (gap_pos hl) _) (mul_pos two_pos (constant_pos _ _))

/-- The special Chernoff parameter gives a mesh-scale exponential estimate
without using any volume bound. -/
theorem centered_tail (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    (h : V → ℝ) (i : V) :
    let μ := volumeLaw J h a l b
    μ.real {φ | gap l / a ≤ φ i - spinMean μ i} ≤ exp (-rate l C / √a) := by
  let μ := volumeLaw J h a l b
  let v := spinMean μ i
  let g := centered i v
  let M := secondConstant l C
  let t := gap l * √a / M
  have hM : 0 < M := constant_pos _ _
  have hgap := gap_pos hl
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
  refine (measure_ge_le_exp_cgf (X := g) (μ := μ) (gap l / a) ht.le
    (tilt_integrable _ _ _ _ i (fun _ => mul_pos hl (pow_pos ha _)) t v)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [hu]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (sq_nonneg t)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  change -t * (gap l / a) + M / (a * √a) * t^2 / 2 ≤ -(gap l ^ 2 / (2*M)) / √a
  have hr := Real.sqrt_pos.mpr ha
  unfold t
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

theorem upper_tail (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b) (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    {h : V → ℝ} (cap : FieldCap J h a) (i : V) :
    (volumeLaw J h a l b).real {φ | 1/a < φ i} ≤ exp (-rate l C / √a) := by
  have := isProbabilityMeasure_gibbsMeasure J h (fun _ => 6*a+a^3*b) (fun _ => l*a^3)
      (fun _ => mul_pos hl (pow_pos ha _))
  have hp : IsProbabilityMeasure (volumeLaw J h a l b) := this
  refine le_trans (measureReal_mono ?_) (centered_tail ha ha1 hl hc hb sym nn row comp h i)
  intro φ hx
  have hmean := upper ha hl hc hb small sym nn row cap comp i
  rw [sub_div] at hmean
  change 1/a < φ i at hx
  change gap l / a ≤ φ i - _
  linarith

theorem site_tail (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b) (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    {h : V → ℝ} (cap : FieldCap J h a) (i : V) :
    (volumeLaw J h a l b).real {φ | 1/a < |φ i|} ≤ 2 * exp (-rate l C / √a) := by
  let μ := volumeLaw J h a l b
  let ν := volumeLaw J (-h) a l b
  have hp : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  have hc' : FieldCap J (-h) a := fun j => by simpa only [Pi.neg_apply, abs_neg] using cap j
  let A := {φ : V → ℝ | 1/a < φ i}
  let B := {φ : V → ℝ | 1/a < -φ i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply i)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply i).neg
  have eq : μ.real B = ν.real A := by
    rw [← integral_indicator_one hA, ← integral_indicator_one hB]
    have hf : (fun φ => A.indicator (1 : (V → ℝ) → ℝ) (-φ)) =
        B.indicator (1 : (V → ℝ) → ℝ) := by
      ext φ
      simp [A, B, Set.indicator]
    rw [← hf]
    exact flip_expect J h b ha hl _
  have sub : {φ : V → ℝ | 1/a < |φ i|} ⊆ A ∪ B := by
    intro φ hx
    change 1/a < |φ i| at hx
    simpa [A,B, abs_eq_max_neg,lt_max_iff] using hx
  rw [two_mul]
  exact (measureReal_mono (μ := μ) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (upper_tail ha ha1 hl hc hb small sym nn row comp cap i)
      (eq.trans_le (upper_tail ha ha1 hl hc hb small sym nn row comp hc' i))))

def admitted (a : ℝ) (S : Finset V) : Set (V → ℝ) := {φ | ∀ i ∈ S, |φ i| ≤ 1/a}

omit [DecidableEq V] in
theorem measurable_admitted (a : ℝ) (S : Finset V) : MeasurableSet (admitted a S) := by
  unfold admitted
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem many_sites (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b) (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    {h : V → ℝ} (cap : FieldCap J h a) (S : Finset V) :
    (volumeLaw J h a l b).real (admitted a S)ᶜ ≤ 2 * S.card * exp (-rate l C / √a) := by
  have eq : (admitted a S)ᶜ = ⋃ i ∈ S, {φ | 1/a < |φ i|} := by
    ext φ
    simp [admitted]
  rw [eq]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    site_tail ha ha1 hl hc hb small sym nn row comp cap i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem conditioning_cost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω}
    (he : MeasurableSet E) (hp : 0 < μ.real E) (A : Set Ω) :
    |μ.real A - μ.real (A ∩ E) / μ.real E| ≤ μ.real Eᶜ := by
  let q := μ.real (A ∩ E) / μ.real E
  have hq : q ≤ 1 := (div_le_one hp).mpr (measureReal_mono inter_subset_right)
  have hq' : 0 ≤ q := div_nonneg measureReal_nonneg hp.le
  have hc := probReal_add_probReal_compl (μ := μ) he
  have hd : μ.real (A \ E) ≤ μ.real Eᶜ := measureReal_mono (sdiff_subset_compl A E)
  have hi : μ.real (A ∩ E) + μ.real (A \ E) = μ.real A := measureReal_inter_add_sdiff he
  have hqe : q * μ.real E = μ.real (A ∩ E) := div_mul_cancel₀ _ hp.ne'
  have hx : μ.real A - q = μ.real (A \ E) - q * μ.real Eᶜ := by
    linarith only [hi, hqe, congrArg (fun y => q*y) hc]
  rw [hx, abs_le]
  have hz : 0 ≤ μ.real Eᶜ := measureReal_nonneg
  constructor <;> linarith [mul_le_mul_of_nonneg_right hq hz, mul_nonneg hq' hz,
    (measureReal_nonneg : 0 ≤ μ.real (A \ E))]

omit [DecidableEq V] in
theorem admitted_pos (ha : 0 < a) (hl : 0 < l) (b : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) (S : Finset V) :
    0 < (volumeLaw J h a l b).real (admitted a S) := by
  have hp : IsProbabilityMeasure (volumeLaw J h a l b) :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  refine lt_of_le_of_ne measureReal_nonneg fun heq => ?_
  have hz := (measureReal_eq_zero_iff (by finiteness)).mp heq.symm
  unfold volumeLaw gibbsMeasure at hz
  rw [withDensity_apply_eq_zero (measurable_density _ _ _ _)] at hz
  have ht : 0 < 1/a := by positivity
  have hpos := Metric.isOpen_ball.measure_pos (volume : Measure (V → ℝ)) ((Metric.nonempty_ball (x := (0 : V → ℝ))).mpr ht)
  refine hpos.ne' (measure_mono_null ?_ hz)
  intro φ hφ
  refine ⟨(ENNReal.ofReal_pos.mpr (density_pos _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _)) φ)).ne', ?_⟩
  intro j _
  rw [Metric.mem_ball, dist_zero_right] at hφ
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm φ j).trans hφ.le)

theorem cut_cost (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b) (small : 8 * (1+C) * a ≤ l)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (comp : Comparisons J a l b)
    {h : V → ℝ} (cap : FieldCap J h a) (S : Finset V) (A : Set (V → ℝ)) :
    let μ := volumeLaw J h a l b
    |μ.real A - μ.real (A ∩ admitted a S) / μ.real (admitted a S)| ≤
      2 * S.card * exp (-rate l C / √a) := by
  have hp : IsProbabilityMeasure (volumeLaw J h a l b) :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _))
  exact (conditioning_cost (measurable_admitted a S) (admitted_pos ha hl b J h S) A).trans
    (many_sites ha ha1 hl hc hb small sym nn row comp cap S)

end Cut

end QuarticField
end
