-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ReferenceCompare
public import QuarticField.ProductTight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology NNReal ENNReal BoundedContinuousFunction
namespace QuarticField.TightComparison

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  {U : Set Space} {P Q : ℕ → State} {T : State} {p : Parameters}

/-- The observation region for coordinate d in a countable exhaustion. -/
abbrev region (d : ℕ) := Metric.ball (0 : Space) ((d : ℝ) + 1)

/-- Sequential continuity on locally Sobolev fields is enough to test local weak convergence. -/
def LocalContinuous (f : Inside U → E) : Prop :=
  ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y → LocalConvergence X Y →
    Tendsto (fun n => f (observe U (X n))) atTop (𝓝 (f (observe U Y)))

/-- Compact containment after a finite initial segment, for a single projection. -/
def Tight (P : ℕ → State) (g : Field → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧
    ∀ᶠ j in atTop, (P j).toMeasure (g ⁻¹' Kᶜ) ≤ ε

omit [PolishSpace E] in
theorem projection_tendsto (h : LocalWeak P T) {f : Inside U → E}
    (hf : Measurable f) (hcont : LocalContinuous f) :
    Tendsto (fun j => (P j).map (fun X => f (observe U X))) atTop
      (𝓝 (T.map (fun X => f (observe U X)))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro u
  have hm : Measurable (fun X => f (observe U X)) := hf.comp (measurable_observe U)
  have he (S : State) : (∫ y, u y ∂(S.map (fun X => f (observe U X))).toMeasure) =
      ∫ X, u (f (observe U X)) ∂S.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
      u.continuous.measurable.aestronglyMeasurable]
  simp_rw [he]
  refine h.2.2 _ ⟨u.continuous.measurable.comp hm, ⟨‖u‖, ?_⟩, ?_⟩
  · intro X
    simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (f (observe U X))
  · intro X Y hx hy hxy
    exact (u.continuous.tendsto _).comp (hcont X Y hx hy hxy)

/-- The same error budget handles an additive comparison error and exact domination. -/
private theorem transfer {g : Field → E} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : Set E, IsCompact K ∧
      ∀ j, ((Q j).map g).toMeasure Kᶜ ≤ δ)
    (hp : ∀ A : Set E, MeasurableSet A → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      (P j).toMeasure.real (g ⁻¹' A) ≤ C * (Q j).toMeasure.real (g ⁻¹' A) + δ) :
    Tight P g := by
  intro ε he
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, Eventually.of_forall fun _ => by rw [ht]; exact le_top⟩
  have he' := ENNReal.toReal_pos he.ne' ht
  let δ := ε.toReal / (C + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have total : C * δ + δ = ε.toReal := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨K, hK, hb⟩ := hq _ (ENNReal.ofReal_pos.mpr hd)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hp Kᶜ hK.measurableSet.compl δ hd] with j hj
  have hsmall := hb j
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hK.measurableSet.compl,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd.le] at hsmall
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
  exact hj.trans ((add_le_add (mul_le_mul_of_nonneg_left hsmall hC) le_rfl).trans_eq total)

/-- Transfer compact containment through a comparison with a locally
weakly convergent sequence. Only the forward inequality is used. -/
theorem of_paired (hQ : LocalWeak Q T) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ F : Inside U → ℝ, Measurable F →
      (∀ y, F y ∈ Icc 0 1) → Recenter.Within C δ (Recenter.E U F (P j)) (Recenter.E U F (Q j)))
    (f : Inside U → E) (hf : Measurable f) (hcont : LocalContinuous f) :
    Tight P (fun X => f (observe U X)) := by
  refine transfer (Q := Q) (hf.comp (measurable_observe U)) hC
    (ProductTight.compact_of_tendsto (projection_tendsto hQ hf hcont)) ?_
  intro A hA δ hd
  let D := f ⁻¹' A
  let F := D.indicator (1 : Inside U → ℝ)
  have hm : Measurable F := measurable_one.indicator (hf hA)
  have hb (y) : F y ∈ Icc 0 1 := by by_cases h : y ∈ D <;> simp [F, h]
  have he (S : State) : Recenter.E U F S = S.toMeasure.real (observe U ⁻¹' D) := by
    rw [← integral_indicator_one (measurable_observe U (hf hA))]
    exact integral_congr_ae (ae_of_all _ fun X => by
      simp only [F, D, Set.indicator, Set.mem_preimage, Pi.one_apply])
  filter_upwards [hc δ hd] with j hj
  have h := (hj F hm hb).1
  rw [he, he] at h
  exact h

/-- One enclosing reference suffices, with no assumptions on the rate of exhaustion. -/
theorem mixtures_of_reference (spin : Inputs.SpinInequalities)
    (fixed : Comparison.FixedDistance p) {s : ℕ} (hs : Encloses U s) (hT : Reference p s T)
    {n : ℕ → ℕ} {B : ℕ → Finset Site} (hn : Exhausts n B)
    (hp : ∀ j, Mixture p (n j) (B j) (P j))
    (f : Inside U → E) (hf : Measurable f) (hcont : LocalContinuous f) :
    Tight P (fun X => f (observe U X)) := by
  obtain ⟨C, hC, hc⟩ := Recenter.paired spin fixed hs
  exact of_paired (hT.2.subseq hn.1) hC (hc n B P hn hp) f hf hcont

theorem encloses_region (d : ℕ) {s : ℕ} (h : 2 * ((d : ℝ) + 1) < (side s : ℝ)) :
    Encloses (region d) s :=
  ⟨0, Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩

/-- Tightness of each fixed projection of any exhausting sequence of mixtures. -/
theorem mixtures (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : ∀ᶠ k in atTop, ∃ T, Reference p (Threshold.refIndex k) T)
    {n : ℕ → ℕ} {B : ℕ → Finset Site} (hn : Exhausts n B)
    (hp : ∀ j, Mixture p (n j) (B j) (P j))
    (d : ℕ) (f : Inside (region d) → E) (hf : Measurable f) (hcont : LocalContinuous f) :
    Tight P (fun X => f (observe (region d) X)) := by
  obtain ⟨k, ⟨S, hS⟩, hk⟩ := (refs.and (Threshold.ref_tendsto.eventually
    (eventually_gt_atTop (2 * ((d : ℝ) + 1))))).exists
  exact mixtures_of_reference spin fixed (encloses_region d hk) hS hn hp f hf hcont

/-- A fixed continuum law dominating the eventual marginals gives tightness
for every measurable projection, even without sequential continuity. -/
theorem of_domination {C : ℝ≥0} (hle : ∀ᶠ j in atTop, marginal (P j) U ≤ C • marginal T U)
    (f : Inside U → E) (hf : Measurable f) : Tight P (fun X => f (observe U X)) := by
  refine transfer (Q := fun _ => T) (hf.comp (measurable_observe U)) C.coe_nonneg ?_ ?_
  · intro δ hd
    obtain ⟨K, hK, hb⟩ := ProductTight.single (T.map (f ∘ observe U)) hd
    exact ⟨K, hK, fun _ => hb⟩
  intro A hA δ hd
  filter_upwards [hle] with j hj
  have h := hj (f ⁻¹' A)
  rw [Measure.coe_nnreal_smul_apply, marginal, marginal,
    Measure.map_apply (measurable_observe U) (hf hA),
    Measure.map_apply (measurable_observe U) (hf hA)] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
  exact hr.trans (le_add_of_nonneg_right hd.le)

/-- Growing reference sides supply their own fixed comparison law. -/
theorem references (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    {sides : ℕ → ℕ} (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (P j))
    (d : ℕ) (f : Inside (region d) → E) (hf : Measurable f) :
    Tight P (fun X => f (observe (region d) X)) := by
  obtain ⟨i, hi, hsize⟩ :=
    (href.and (hs.eventually (eventually_gt_atTop (2 * ((d : ℝ) + 1))))).exists
  obtain ⟨C, _, hc⟩ := Recenter.reference_compare spin fixed (encloses_region d hsize)
  refine of_domination (C := C) (T := P i) ?_ f hf
  filter_upwards [href, hs.eventually (eventually_ge_atTop (side (sides i) : ℝ))] with j hj hle
  have hside : side (sides i) ≤ side (sides j) := by exact_mod_cast hle
  have hidx : sides i ≤ sides j := by unfold side at hside; omega
  exact (hc (sides j) hidx (P j) (P i) hj hi).1

/-- Assemble the coordinate estimates into the input to `ProductTight.subseq`.
Each coordinate may have its own compact set and starting index. -/
theorem product_tight {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {g : Field → ∀ i, Y i} (hg : Measurable g) (ht : ∀ i, Tight P (fun X => g X i)) :
    ProductTight.EventuallyTight (fun j => (P j).map g) := by
  intro i ε he
  obtain ⟨K, hK, hb⟩ := ht i ε he
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb] with j hj
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hg ((measurable_pi_apply i) hK.measurableSet.compl)]
  exact hj

end QuarticField.TightComparison
end
