-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HilbertSpin

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace QuarticField
namespace HilbertSpin

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centers lie in the original compact set, so any uniform norm
bound on that set also applies to all the replacement weights. -/
private theorem net_span {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧
      ∀ x ∈ K, ∃ y ∈ K, y ∈ V ∧ ‖x - y‖ ≤ r := by
  obtain ⟨T, hTK, hT, cover⟩ := hK.finite_cover_balls hr
  refine ⟨Submodule.span ℝ T, FiniteDimensional.span_of_finite ℝ hT, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (cover hx)
  obtain ⟨hyT, hnear⟩ := Set.mem_iUnion.mp hy
  refine ⟨y, hTK hyT, Submodule.subset_span hyT, ?_⟩
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp hnear).le

private theorem map_estimate {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : ProbabilityMeasure Ω) {F : Ω → B} (hF : Measurable F) {g : B → ℝ}
    (hg : Measurable g) {c : ℝ} (hi : Integrable (fun ω => g (F ω)) μ.toMeasure)
    (hb : (∫ ω, g (F ω) ∂μ.toMeasure) ≤ c) :
    Integrable g (μ.map F).toMeasure ∧ (∫ z, g z ∂(μ.map F).toMeasure) ≤ c := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hg.aestronglyMeasurable
    hF.aemeasurable, integral_map hF.aemeasurable hg.aestronglyMeasurable]
  exact ⟨hi, hb⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- One subspace at each accuracy works simultaneously for all finite
spin systems with weights in K. The second moment bound is independent
of the accuracy, the index set and the law of the spins. -/
theorem approximation (e : H ≃L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
      ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧
        ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I]
          (μ : ProbabilityMeasure Ω) (φ : Ω → I → ℝ) (v : I → E),
          Measurable φ →
          (∀ i j, Integrable (fun ω => φ ω i * φ ω j) μ.toMeasure) →
          (∀ i j, 0 ≤ ∫ ω, φ ω i * φ ω j ∂μ.toMeasure) →
          (∑ i, ∑ j, ∫ ω, φ ω i * φ ω j ∂μ.toMeasure) ≤ C →
          (∀ i, v i ∈ K) →
          ∃ ν : ProbabilityMeasure (E × E),
            ν.map Prod.fst = μ.map (fun ω => ∑ i, φ ω i • v i) ∧
            (∀ᵐ z ∂ν.toMeasure, z.2 ∈ V) ∧
            Integrable (fun z => ‖z.2‖ ^ 2) ν.toMeasure ∧
            (∫ z, ‖z.2‖ ^ 2 ∂ν.toMeasure) ≤ M ∧
            Integrable (fun z => ‖z.1 - z.2‖ ^ 2) ν.toMeasure ∧
            (∫ z, ‖z.1 - z.2‖ ^ 2 ∂ν.toMeasure) ≤ δ := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let A := ‖e.toContinuousLinearMap‖ ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C * R ^ 2 * A + 1, by positivity, ?_⟩
  intro δ hδ
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt hδ (C * A)
  have herr : C * (Real.sqrt t) ^ 2 * A ≤ δ := by
    rw [Real.sq_sqrt ht.le, mul_right_comm]
    exact hsmall.le
  obtain ⟨V, hV, net⟩ := net_span hK (Real.sqrt_pos.mpr ht)
  refine ⟨V, hV, ?_⟩
  intro Ω I _ _ μ φ v hφ hi hn hc hv
  choose w hwK hwV hnear using fun i => net (v i) (hv i)
  have hw (i) : ‖w i‖ ≤ R := hR _ (hwK i)
  obtain ⟨iw, bw⟩ := second_moment_equiv e hφ hi hn hc w hw
  obtain ⟨idiff, bdiff⟩ := second_moment_equiv e hφ hi hn hc (fun i => v i - w i) hnear
  simp only [smul_sub, Finset.sum_sub_distrib] at idiff bdiff
  -- Both sums use the same spins, so their difference has weights v - w.
  let F (ω : Ω) := (∑ i, φ ω i • v i, ∑ i, φ ω i • w i)
  have hm (u : I → E) : Measurable (fun ω => ∑ i, φ ω i • u i) := by
    have h : Continuous (fun x : I → ℝ => ∑ i, x i • u i) := by fun_prop
    exact h.measurable.comp hφ
  have hF : Measurable F := (hm v).prodMk (hm w)
  refine ⟨μ.map F, ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hF]
    rfl
  · have hs : MeasurableSet {z : E × E | z.2 ∈ V} :=
      V.isClosed_of_finiteDimensional.measurableSet.preimage measurable_snd
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hF.aemeasurable hs]
    exact Filter.Eventually.of_forall fun ω => V.sum_mem fun i _ => V.smul_mem _ (hwV i)
  · have val := map_estimate μ hF (g := fun z => ‖z.2‖ ^ 2) (by fun_prop) iw
      (bw.trans (le_add_of_nonneg_right zero_le_one))
    have err := map_estimate μ hF (g := fun z => ‖z.1 - z.2‖ ^ 2) (by fun_prop) idiff
      (bdiff.trans herr)
    exact ⟨val.1, val.2, err⟩

end HilbertSpin
end QuarticField
end
