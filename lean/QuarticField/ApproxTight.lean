-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ProductTight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Classical Topology ENNReal
namespace QuarticField

variable {E : Type*} [MetricSpace E]

/-- Compact approximation at each positive spatial resolution. The starting
index and the approximating compact set may depend on both tolerances. -/
def ApproxTight [MeasurableSpace E] (μ : ℕ → ProbabilityMeasure E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set E, IsCompact K ∧
      ∀ᶠ n in atTop, (μ n).toMeasure {x | ¬ ∃ y ∈ K, dist x y ≤ δ} ≤ ε

namespace ApproxTight

/-- At each requested scale a single compact approximant gives a finite
cover of the whole intersection. The individual closed neighborhoods
may themselves fail to be compact in an infinite-dimensional space. -/
theorem compact_inter [CompleteSpace E] {d : ℕ → ℝ} (hd : ∀ j, 0 < d j)
    (hl : Tendsto d atTop (𝓝 0)) {K : ℕ → Set E} (hK : ∀ j, IsCompact (K j)) :
    IsCompact (⋂ j, Metric.cthickening (d j) (K j)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨Metric.totallyBounded_iff.mpr ?_, (isClosed_iInter fun _ =>
      Metric.isClosed_cthickening).isComplete⟩
  intro ρ hρ
  obtain ⟨j, hj⟩ := (hl.eventually (gt_mem_nhds (half_pos hρ))).exists
  obtain ⟨T, _, ht, hcover⟩ := (hK j).finite_cover_balls (half_pos hρ)
  refine ⟨T, ht, ?_⟩
  intro x hx
  have hn : x ∈ Metric.thickening (ρ / 2) (K j) :=
    Metric.cthickening_subset_thickening (δ₁ := ⟨d j, (hd j).le⟩) hj _ (mem_iInter.mp hx j)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hn
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  refine mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle x y z).trans_lt
    ((add_lt_add hxy (Metric.mem_ball.mp hyz)).trans_eq (add_halves ρ))

variable [MeasurableSpace E] {μ : ℕ → ProbabilityMeasure E}

/-- Enlarge the compact approximant to include a compact set for each
of the finitely many laws before the eventual bound starts. -/
theorem uniform (h : ApproxTight μ)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (he : 0 < ε)
    (initial : ∀ n, ∃ L : Set E, IsCompact L ∧ (μ n).toMeasure Lᶜ ≤ ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ n, (μ n).toMeasure (Metric.cthickening δ K)ᶜ ≤ ε := by
  obtain ⟨K, hK, ht⟩ := h δ hδ ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  choose L hL hb using initial
  refine ⟨K ∪ ⋃ n ∈ Iio N, L n, hK.union
    ((finite_Iio N).isCompact_biUnion fun n _ => hL n), ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hb n)
    intro x hx
    exact Metric.mem_cthickening_of_dist_le x x _ _
      (Or.inr (mem_iUnion₂.mpr ⟨n, hn, hx⟩)) (by simpa using hδ.le)
  · refine (measure_mono ?_).trans (hN n hn)
    intro x hx
    rintro ⟨y, hy, hxy⟩
    exact hx (Metric.mem_cthickening_of_dist_le x y _ _ (Or.inl hy) hxy)

variable [CompleteSpace E]

/-- On a complete metric space the only individual compact containment
needed is for the initial terms at each scale. -/
theorem compact_of_single (h : ApproxTight μ)
    (initial : ∀ n (η : ℝ≥0∞), 0 < η → ∃ L : Set E, IsCompact L ∧ (μ n).toMeasure Lᶜ ≤ η)
    (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ n, (μ n).toMeasure Kᶜ ≤ ε := by
  let d := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd (j) : 0 < d j := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨η, hη, hs⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ℕ
  choose K hK hb using fun j => h.uniform (hd j) (hη j) (fun n => initial n _ (hη j))
  refine ⟨_, compact_inter hd hl hK, ?_⟩
  intro n
  rw [compl_iInter]
  refine (measure_iUnion_le _).trans (le_trans ?_ hs.le)
  exact tsum_le_tsum (fun j => hb j n)

variable [SecondCountableTopology E] [BorelSpace E]

/-- On a complete separable metric space the approximate compact bounds
give a single compact set controlling every term of the sequence. -/
theorem compact (h : ApproxTight μ) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ n, (μ n).toMeasure Kᶜ ≤ ε :=
  h.compact_of_single (fun n _ hη => ProductTight.single (μ n) hη) ε he

theorem tight (h : ApproxTight μ) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε he => ?_
  obtain ⟨K, hK, hb⟩ := h.compact ε he
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact hb n

/-- Weak subsequential convergence for the approximated laws. -/
theorem subseq (h : ApproxTight μ) :
    ∃ ν, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (μ ∘ σ) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) := isCompact_closure_of_isTightMeasureSet h.tight
  obtain ⟨ν, _, σ, hσ, hv⟩ := hc.tendsto_subseq (x := μ) fun n =>
    subset_closure (mem_range_self n)
  exact ⟨ν, σ, hσ, hv⟩

end ApproxTight
end QuarticField
end
