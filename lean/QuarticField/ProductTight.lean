-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Classical Topology ENNReal
namespace QuarticField.ProductTight

/-- Compact containment for one law on a Polish space. -/
theorem single {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ μ.toMeasure Kᶜ ≤ ε := by
  obtain ⟨K, hK, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ.toMeasure)) ε he
  exact ⟨K, hK, hb _ (mem_singleton _)⟩

/-- Converse Prokhorov applied to the relatively compact range of a
convergent sequence gives one compact set valid even at the first term. -/
theorem compact_of_tendsto {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν)) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ n, (μ n).toMeasure Kᶜ ≤ ε := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hc : IsCompact (closure (range μ)) :=
    h.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  obtain ⟨K, hK, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_isCompact_closure hc) ε he
  exact ⟨K, hK, fun n => hb _ ⟨μ n, mem_range_self n, rfl⟩⟩

variable {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

/-- Each marginal has a compact containment estimate after an initial
segment allowed to depend on both the coordinate and the tolerance. -/
def EventuallyTight (P : ℕ → ProbabilityMeasure (∀ i, E i)) : Prop :=
  ∀ (i : ℕ) (ε : ℝ≥0∞), 0 < ε →
    ∃ K : Set (E i), IsCompact K ∧
      ∀ᶠ n in atTop, (P n).toMeasure ((fun x => x i) ⁻¹' Kᶜ) ≤ ε

variable {P : ℕ → ProbabilityMeasure (∀ i, E i)}

/-- Enlarge the compact set for one coordinate by finitely many compact
sets for the initial laws. No uniform starting index over i is needed. -/
theorem EventuallyTight.uniform (h : EventuallyTight P) (i : ℕ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set (E i), IsCompact K ∧
      ∀ n, (P n).toMeasure ((fun x => x i) ⁻¹' Kᶜ) ≤ ε := by
  obtain ⟨K, hK, ht⟩ := h i ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  have initial (n : ℕ) : ∃ L : Set (E i), IsCompact L ∧
      (P n).toMeasure ((fun x => x i) ⁻¹' Lᶜ) ≤ ε := by
    obtain ⟨L, hL, hsmall⟩ := single ((P n).map (fun x => x i)) he
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_pi_apply i) hL.isClosed.measurableSet.compl] at hsmall
    exact ⟨L, hL, hsmall⟩
  choose L hL hb using initial
  refine ⟨K ∪ ⋃ n ∈ Iio N, L n,
    hK.union ((finite_Iio N).isCompact_biUnion fun n _ => hL n), ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · have sub : L n ⊆ K ∪ ⋃ j ∈ Iio N, L j :=
      fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨n, hn, hx⟩)
    exact (measure_mono (preimage_mono (compl_subset_compl.mpr sub))).trans (hb n)
  · exact (measure_mono (preimage_mono (compl_subset_compl.mpr subset_union_left))).trans (hN n hn)

/-- Split the error into summable positive tolerances. The complement of
the product lies in the union of the marginal exceptions. -/
theorem EventuallyTight.compact (h : EventuallyTight P) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set (∀ i, E i), IsCompact K ∧ ∀ n, (P n).toMeasure Kᶜ ≤ ε := by
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ℕ
  choose K hK hb using fun i => h.uniform i (hδ i)
  refine ⟨{x | ∀ i, x i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  intro n
  let A : ℕ → Set (∀ i, E i) := fun i => (fun x => x i) ⁻¹' (K i)ᶜ
  have hsub : {x : ∀ i, E i | ∀ i, x i ∈ K i}ᶜ ⊆ ⋃ i, A i := by
    intro x hx
    exact mem_iUnion.mpr (not_forall.mp hx)
  exact (measure_mono hsub).trans ((measure_iUnion_le A).trans
    ((tsum_le_tsum (f := fun i => (P n).toMeasure (A i)) (g := δ) fun i => hb i n).trans hs.le))

/-- The entire sequence of joint laws is tight. -/
theorem EventuallyTight.tight (h : EventuallyTight P) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range P) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ he => ?_
  obtain ⟨K, hK, hb⟩ := h.compact he
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact hb n

/-- Prokhorov on the countable product gives a subsequence converging
weakly as joint laws. No independence of the coordinates is needed. -/
theorem subseq (h : EventuallyTight P) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (P ∘ σ) atTop (𝓝 Q) := by
  have hc : IsCompact (closure (range P)) := isCompact_closure_of_isTightMeasureSet h.tight
  obtain ⟨Q, _, σ, hσ, hQ⟩ := hc.tendsto_subseq (x := P) fun n =>
    subset_closure (mem_range_self n)
  exact ⟨Q, σ, hσ, hQ⟩

/-- In particular one may use convergent marginals as the containment
input for extraction of a joint limit. -/
theorem subseq_of_marginal_tendsto
    (h : ∀ i, ∃ ν : ProbabilityMeasure (E i),
      Tendsto (fun n => (P n).map (fun x => x i)) atTop (𝓝 ν)) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (P ∘ σ) atTop (𝓝 Q) := by
  apply subseq
  intro i ε he
  obtain ⟨_, ht⟩ := h i
  obtain ⟨K, hK, hb⟩ := compact_of_tendsto ht ε he
  refine ⟨K, hK, Eventually.of_forall fun n => ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_pi_apply i) hK.isClosed.measurableSet.compl] using hb n

end QuarticField.ProductTight
end
