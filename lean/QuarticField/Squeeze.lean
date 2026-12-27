-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Notation

@[expose] public section
namespace QuarticField.Squeeze

open MeasureTheory Filter Set
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem indicator_const_ae_eq_of_ae_eq {Ω α : Type*} {m₀ : MeasurableSpace Ω} [Zero α]
    {μ : Measure Ω} {s s' : Set Ω} (hss' : s =ᵐ[μ] s') (c : α) :
    s.indicator (fun _ => c) =ᵐ[μ] s'.indicator (fun _ => c) := by
  filter_upwards [hss'] with ω hω
  by_cases h : ω ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (hω.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hs' => h (hω.mpr hs'))]

theorem aestronglyMeasurable_indicator_const_of_eventuallyMeasurableSet {Ω : Type*}
    {e m₀ : MeasurableSpace Ω} {μ : Measure Ω} {s : Set Ω}
    (hs : EventuallyMeasurableSet e (ae μ) s) (c : ℝ) :
    AEStronglyMeasurable[e] (s.indicator fun _ => c) μ := by
  obtain ⟨s', hs', hss'⟩ := hs
  have hsm : StronglyMeasurable[e] (s'.indicator fun _ : Ω => c) :=
    (stronglyMeasurable_const : StronglyMeasurable[e] fun _ : Ω => c).indicator hs'
  exact ⟨s'.indicator fun _ => c, hsm, indicator_const_ae_eq_of_ae_eq hss' c⟩

theorem aestronglyMeasurable_of_le_eventuallyMeasurableSpace {Ω : Type*}
    {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (h₁₂ : m₁ ≤ eventuallyMeasurableSpace m₂ (ae μ)) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[m₁] f μ) :
    AEStronglyMeasurable[m₂] f μ := by
  obtain ⟨f₀, hf₀, hff₀⟩ := hf
  suffices h₀ : AEStronglyMeasurable[m₂] f₀ μ from h₀.congr hff₀.symm
  clear hff₀ f
  induction f₀, hf₀ using StronglyMeasurable.induction with
  | @ind c s hs =>
    exact aestronglyMeasurable_indicator_const_of_eventuallyMeasurableSet (h₁₂ s hs) c
  | @add f₁ f₂ _ _ _ _ ih₁ ih₂ =>
    exact AEStronglyMeasurable.add ih₁ ih₂
  | @lim fs g _ _ ih hlim =>
    let ψ : ℕ → Ω → ℝ := fun n => (ih n).mk (fs n)
    have hψ_sm : ∀ n, StronglyMeasurable[m₂] (ψ n) := fun n => (ih n).stronglyMeasurable_mk
    have hψ_m : ∀ n, Measurable[m₂] (ψ n) := fun n => (hψ_sm n).measurable
    have hψ_ae : ∀ n, fs n =ᵐ[μ] ψ n := fun n => (ih n).ae_eq_mk
    let S : Set Ω :=
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ (_ : N ≤ i), ⋂ j : ℕ, ⋂ (_ : N ≤ j),
        {ω | |ψ i ω - ψ j ω| ≤ 1 / ((k : ℝ) + 1)}
    have hS : MeasurableSet[m₂] S := by
      refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      have hdiff : Measurable[m₂] (fun ω => |ψ i ω - ψ j ω|) :=
        continuous_abs.measurable.comp ((hψ_m i).sub (hψ_m j))
      exact hdiff measurableSet_Iic
    have hS_cauchy : ∀ ω, ω ∈ S ↔ CauchySeq (fun n => ψ n ω) := by
      intro ω
      rw [Metric.cauchySeq_iff]
      constructor
      · intro hω ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        have hk' := mem_iInter.mp hω k
        obtain ⟨N, hN⟩ := mem_iUnion.mp hk'
        refine ⟨N, fun i hi j hj => ?_⟩
        have hij : |ψ i ω - ψ j ω| ≤ 1 / ((k : ℝ) + 1) :=
          mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hN i) hi) j) hj
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hij hk
      · intro hc
        refine mem_iInter.mpr fun k => ?_
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨N, hN⟩ := hc (1 / ((k : ℝ) + 1)) hpos
        refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
          mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
        have hlt := hN i hi j hj
        rw [Real.dist_eq] at hlt
        exact le_of_lt hlt
    let g' : Ω → ℝ := S.indicator (fun ω => limUnder atTop (fun n => ψ n ω))
    let ψ' : ℕ → Ω → ℝ := fun n => S.indicator (ψ n)
    have hψ'_m : ∀ n, Measurable[m₂] (ψ' n) :=
      fun n => ((hψ_sm n).indicator hS).measurable
    have h_pt : ∀ ω, Tendsto (fun n => ψ' n ω) atTop (𝓝 (g' ω)) := by
      intro ω
      by_cases hω : ω ∈ S
      · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete ((hS_cauchy ω).mp hω)
        have hlim_eq : limUnder atTop (fun n => ψ n ω) = l := hl.limUnder_eq
        simpa only [ψ', g', indicator_of_mem hω, hlim_eq] using hl
      · simpa only [ψ', g', indicator_of_notMem hω] using tendsto_const_nhds
    have hg'_m : Measurable[m₂] g' :=
      @measurable_of_tendsto_metrizable Ω ℝ m₂ _ _ _ _ ψ' g' hψ'_m (tendsto_pi_nhds.mpr h_pt)
    refine ⟨g', hg'_m.stronglyMeasurable, ?_⟩
    filter_upwards [ae_all_iff.mpr hψ_ae] with ω hω
    have ht : Tendsto (fun n => ψ n ω) atTop (𝓝 (g ω)) :=
      (hlim ω).congr hω
    have hωS : ω ∈ S := (hS_cauchy ω).mpr ht.cauchySeq
    simp only [g', indicator_of_mem hωS, ht.limUnder_eq]

theorem condExp_condExp_of_le_eventuallyMeasurableSpace {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    (f : Ω → ℝ) :
    μ[μ[f | e] | t] =ᵐ[μ] μ[f | t] := by
  by_cases hf : Integrable f μ
  swap
  · simp_rw [condExp_of_not_integrable hf, condExp_zero]
    rfl
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' ht
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  obtain ⟨s', hs', hss'⟩ := hte s hs
  rw [setIntegral_condExp ht integrable_condExp hs, setIntegral_condExp ht hf hs,
    Measure.restrict_congr_set hss', setIntegral_condExp he hf hs']

theorem condExp_trace_ae_le_of_majorant' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : μ[f | e] ≤ᵐ[μ] g) :
    μ[f | t] ≤ᵐ[μ] g :=
  (condExp_condExp_of_le_eventuallyMeasurableSpace ht he hte f).symm.trans_le
    ((condExp_mono integrable_condExp hg_int hfg).trans_eq
      (condExp_of_aestronglyMeasurable' ht hg_meas hg_int))

theorem ae_le_condExp_trace_of_minorant' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : g ≤ᵐ[μ] μ[f | e]) :
    g ≤ᵐ[μ] μ[f | t] :=
  (condExp_of_aestronglyMeasurable' ht hg_meas hg_int).symm.trans_le
    ((condExp_mono hg_int integrable_condExp hfg).trans_eq
      (condExp_condExp_of_le_eventuallyMeasurableSpace ht he hte f))

theorem integral_abs_condExp_sub_le_sum_deficits_of_majorant' {Ω : Type*}
    {t e m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : μ[f | e] ≤ᵐ[μ] g) :
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      (∫ ω, (g ω - μ[f | e] ω) ∂μ) + ∫ ω, (g ω - μ[f | t] ω) ∂μ := by
  have hft : μ[f | t] ≤ᵐ[μ] g :=
    condExp_trace_ae_le_of_majorant' ht he hte hg_meas hg_int hfg
  have hpt : ∀ᵐ ω ∂μ,
      |μ[f | e] ω - μ[f | t] ω| ≤ (g ω - μ[f | e] ω) + (g ω - μ[f | t] ω) := by
    filter_upwards [hfg, hft] with ω h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_def₁ : Integrable (fun ω => g ω - μ[f | e] ω) μ := hg_int.sub integrable_condExp
  have hint_def₂ : Integrable (fun ω => g ω - μ[f | t] ω) μ := hg_int.sub integrable_condExp
  calc
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ
        ≤ ∫ ω, ((g ω - μ[f | e] ω) + (g ω - μ[f | t] ω)) ∂μ :=
      integral_mono_ae (integrable_condExp.sub integrable_condExp).abs
        (hint_def₁.add hint_def₂) hpt
    _ = (∫ ω, (g ω - μ[f | e] ω) ∂μ) + ∫ ω, (g ω - μ[f | t] ω) ∂μ :=
      integral_add hint_def₁ hint_def₂

theorem integral_abs_condExp_sub_le_of_majorant' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : μ[f | e] ≤ᵐ[μ] g) :
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      ((∫ ω, g ω ∂μ) - ∫ ω, f ω ∂μ) + ((∫ ω, g ω ∂μ) - ∫ ω, f ω ∂μ) := by
  have he_int : ∫ ω, μ[f | e] ω ∂μ = ∫ ω, f ω ∂μ := by
    simpa only [setIntegral_univ] using setIntegral_condExp he hf MeasurableSet.univ
  have ht_int : ∫ ω, μ[f | t] ω ∂μ = ∫ ω, f ω ∂μ := by
    simpa only [setIntegral_univ] using setIntegral_condExp ht hf MeasurableSet.univ
  calc
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ
        ≤ (∫ ω, (g ω - μ[f | e] ω) ∂μ) + ∫ ω, (g ω - μ[f | t] ω) ∂μ :=
      integral_abs_condExp_sub_le_sum_deficits_of_majorant' ht he hte hg_meas hg_int hfg
    _ = ((∫ ω, g ω ∂μ) - ∫ ω, f ω ∂μ) + ((∫ ω, g ω ∂μ) - ∫ ω, f ω ∂μ) := by
      rw [integral_sub hg_int integrable_condExp, integral_sub hg_int integrable_condExp,
        he_int, ht_int]

theorem integral_abs_condExp_sub_le_sum_deficits_of_minorant' {Ω : Type*}
    {t e m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : g ≤ᵐ[μ] μ[f | e]) :
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      (∫ ω, (μ[f | e] ω - g ω) ∂μ) + ∫ ω, (μ[f | t] ω - g ω) ∂μ := by
  have hft : g ≤ᵐ[μ] μ[f | t] :=
    ae_le_condExp_trace_of_minorant' ht he hte hg_meas hg_int hfg
  have hpt : ∀ᵐ ω ∂μ,
      |μ[f | e] ω - μ[f | t] ω| ≤ (μ[f | e] ω - g ω) + (μ[f | t] ω - g ω) := by
    filter_upwards [hfg, hft] with ω h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_def₁ : Integrable (fun ω => μ[f | e] ω - g ω) μ := integrable_condExp.sub hg_int
  have hint_def₂ : Integrable (fun ω => μ[f | t] ω - g ω) μ := integrable_condExp.sub hg_int
  calc
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ
        ≤ ∫ ω, ((μ[f | e] ω - g ω) + (μ[f | t] ω - g ω)) ∂μ :=
      integral_mono_ae (integrable_condExp.sub integrable_condExp).abs
        (hint_def₁.add hint_def₂) hpt
    _ = (∫ ω, (μ[f | e] ω - g ω) ∂μ) + ∫ ω, (μ[f | t] ω - g ω) ∂μ :=
      integral_add hint_def₁ hint_def₂

theorem integral_abs_condExp_sub_le_of_minorant' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg_meas : AEStronglyMeasurable[t] g μ) (hg_int : Integrable g μ)
    (hfg : g ≤ᵐ[μ] μ[f | e]) :
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ) + ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ) := by
  have he_int : ∫ ω, μ[f | e] ω ∂μ = ∫ ω, f ω ∂μ := by
    simpa only [setIntegral_univ] using setIntegral_condExp he hf MeasurableSet.univ
  have ht_int : ∫ ω, μ[f | t] ω ∂μ = ∫ ω, f ω ∂μ := by
    simpa only [setIntegral_univ] using setIntegral_condExp ht hf MeasurableSet.univ
  calc
    ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ
        ≤ (∫ ω, (μ[f | e] ω - g ω) ∂μ) + ∫ ω, (μ[f | t] ω - g ω) ∂μ :=
      integral_abs_condExp_sub_le_sum_deficits_of_minorant' ht he hte hg_meas hg_int hfg
    _ = ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ) + ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ) := by
      rw [integral_sub integrable_condExp hg_int, integral_sub integrable_condExp hg_int,
        he_int, ht_int]

private theorem ae_eq_of_integral_abs_sub_le_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {h₁ h₂ : Ω → ℝ} (hint₁ : Integrable h₁ μ) (hint₂ : Integrable h₂ μ)
    (hle : ∫ ω, |h₁ ω - h₂ ω| ∂μ ≤ 0) :
    h₁ =ᵐ[μ] h₂ := by
  have hnonneg : 0 ≤ ∫ ω, |h₁ ω - h₂ ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have heq : ∫ ω, |h₁ ω - h₂ ω| ∂μ = 0 := le_antisymm hle hnonneg
  have hae : (fun ω => |h₁ ω - h₂ ω|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hint₁.sub hint₂).abs).mp heq
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

theorem condExp_ae_eq_of_majorants_filter' {Ω : Type*} {t t' e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    (ht' : t' ≤ eventuallyMeasurableSpace t (ae μ))
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : Ω → ℝ} (hf : Integrable f μ) {g : ι → Ω → ℝ}
    (hg_meas : ∀ᶠ n in l, AEStronglyMeasurable[t'] (g n) μ)
    (hg_int : ∀ᶠ n in l, Integrable (g n) μ)
    (hg_maj : ∀ᶠ n in l, μ[f | e] ≤ᵐ[μ] g n)
    (hg_lim : Tendsto (fun n => ∫ ω, g n ω ∂μ) l (𝓝 (∫ ω, f ω ∂μ))) :
    μ[f | e] =ᵐ[μ] μ[f | t] := by
  have hbd : ∀ᶠ n in l, ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      ((∫ ω, g n ω ∂μ) - ∫ ω, f ω ∂μ) + ((∫ ω, g n ω ∂μ) - ∫ ω, f ω ∂μ) := by
    filter_upwards [hg_meas, hg_int, hg_maj] with n hmeas hint hmaj
    exact integral_abs_condExp_sub_le_of_majorant' ht he hte hf
      (aestronglyMeasurable_of_le_eventuallyMeasurableSpace ht' hmeas) hint hmaj
  have hrhs : Tendsto
      (fun n => ((∫ ω, g n ω ∂μ) - ∫ ω, f ω ∂μ) + ((∫ ω, g n ω ∂μ) - ∫ ω, f ω ∂μ))
      l (𝓝 0) := by
    have hsub : Tendsto (fun n => (∫ ω, g n ω ∂μ) - ∫ ω, f ω ∂μ) l (𝓝 0) := by
      simpa only [sub_self] using hg_lim.sub (tendsto_const_nhds (x := ∫ ω, f ω ∂μ))
    simpa only [add_zero] using hsub.add hsub
  have hle : ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤ 0 :=
    ge_of_tendsto hrhs hbd
  exact ae_eq_of_integral_abs_sub_le_zero integrable_condExp integrable_condExp hle

theorem condExp_ae_eq_of_minorants_filter' {Ω : Type*} {t t' e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    (ht' : t' ≤ eventuallyMeasurableSpace t (ae μ))
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : Ω → ℝ} (hf : Integrable f μ) {g : ι → Ω → ℝ}
    (hg_meas : ∀ᶠ n in l, AEStronglyMeasurable[t'] (g n) μ)
    (hg_int : ∀ᶠ n in l, Integrable (g n) μ)
    (hg_min : ∀ᶠ n in l, g n ≤ᵐ[μ] μ[f | e])
    (hg_lim : Tendsto (fun n => ∫ ω, g n ω ∂μ) l (𝓝 (∫ ω, f ω ∂μ))) :
    μ[f | e] =ᵐ[μ] μ[f | t] := by
  have hbd : ∀ᶠ n in l, ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤
      ((∫ ω, f ω ∂μ) - ∫ ω, g n ω ∂μ) + ((∫ ω, f ω ∂μ) - ∫ ω, g n ω ∂μ) := by
    filter_upwards [hg_meas, hg_int, hg_min] with n hmeas hint hmin
    exact integral_abs_condExp_sub_le_of_minorant' ht he hte hf
      (aestronglyMeasurable_of_le_eventuallyMeasurableSpace ht' hmeas) hint hmin
  have hrhs : Tendsto
      (fun n => ((∫ ω, f ω ∂μ) - ∫ ω, g n ω ∂μ) + ((∫ ω, f ω ∂μ) - ∫ ω, g n ω ∂μ))
      l (𝓝 0) := by
    have hsub : Tendsto (fun n => (∫ ω, f ω ∂μ) - ∫ ω, g n ω ∂μ) l (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ ω, f ω ∂μ)).sub hg_lim
    simpa only [add_zero] using hsub.add hsub
  have hle : ∫ ω, |μ[f | e] ω - μ[f | t] ω| ∂μ ≤ 0 :=
    ge_of_tendsto hrhs hbd
  exact ae_eq_of_integral_abs_sub_le_zero integrable_condExp integrable_condExp hle

theorem condExp_mul_ae_eq_of_condExp_eq' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {f h : Ω → ℝ} (hf : Integrable f μ) (hfe : μ[f | e] =ᵐ[μ] μ[f | t])
    (hh_meas : AEStronglyMeasurable[e] h μ) {C : ℝ} (hh_bdd : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ C) :
    μ[f * h | t] =ᵐ[μ] μ[f | t] * μ[h | t] := by
  have hh_m₀ : AEStronglyMeasurable h μ := hh_meas.mono he
  have hfh_int : Integrable (f * h) μ := hf.mul_bdd hh_m₀ hh_bdd
  have hh_int : Integrable h μ := by
    simpa only [mul_one] using (integrable_const (1 : ℝ)).bdd_mul hh_m₀ hh_bdd
  have hth_int : Integrable (μ[f | t] * h) μ :=
    integrable_condExp.mul_bdd hh_m₀ hh_bdd
  have h1 : μ[f * h | t] =ᵐ[μ] μ[μ[f * h | e] | t] :=
    (condExp_condExp_of_le_eventuallyMeasurableSpace ht he hte (f * h)).symm
  have h2 : μ[f * h | e] =ᵐ[μ] μ[f | e] * h :=
    condExp_mul_of_aestronglyMeasurable_right hh_meas hfh_int hf
  have h3 : μ[f | e] * h =ᵐ[μ] μ[f | t] * h :=
    hfe.mul EventuallyEq.rfl
  have h4 : μ[μ[f * h | e] | t] =ᵐ[μ] μ[μ[f | t] * h | t] :=
    condExp_congr_ae (h2.trans h3)
  have h5 : μ[μ[f | t] * h | t] =ᵐ[μ] μ[f | t] * μ[h | t] :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hth_int hh_int
  exact h1.trans (h4.trans h5)

private theorem indicator_inter_one_eq_mul {Ω : Type*} (A B : Set Ω) :
    (A ∩ B).indicator (fun _ => (1 : ℝ)) =
      A.indicator (fun _ => (1 : ℝ)) * B.indicator (fun _ => (1 : ℝ)) := by
  ext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

theorem condProb_inter_ae_eq_mul' {Ω : Type*} {t e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    {A B : Set Ω} (hA : NullMeasurableSet A μ) (hB : EventuallyMeasurableSet e (ae μ) B)
    (hAe : μ⟦A | e⟧ =ᵐ[μ] μ⟦A | t⟧) :
    μ⟦A ∩ B | t⟧ =ᵐ[μ] μ⟦A | t⟧ * μ⟦B | t⟧ := by
  have hA_int : Integrable (A.indicator fun _ : Ω => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator₀ hA
  have hB_meas : AEStronglyMeasurable[e] (B.indicator fun _ : Ω => (1 : ℝ)) μ :=
    aestronglyMeasurable_indicator_const_of_eventuallyMeasurableSet hB 1
  have hB_bdd : ∀ᵐ ω ∂μ, ‖B.indicator (fun _ : Ω => (1 : ℝ)) ω‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun ω => by by_cases hω : ω ∈ B <;> simp [hω]
  rw [indicator_inter_one_eq_mul]
  exact condExp_mul_ae_eq_of_condExp_eq' ht he hte hA_int hAe hB_meas hB_bdd

theorem condProb_inter_ae_eq_mul_of_interior_indicators' {Ω : Type*}
    {i t e e' m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : t ≤ m₀) (he : e ≤ m₀) (hte : t ≤ eventuallyMeasurableSpace e (ae μ))
    (hi : i ≤ eventuallyMeasurableSpace m₀ (ae μ))
    (he' : e' ≤ eventuallyMeasurableSpace e (ae μ))
    (h_ind : ∀ A, MeasurableSet[i] A → μ⟦A | e⟧ =ᵐ[μ] μ⟦A | t⟧)
    {A B : Set Ω} (hA : MeasurableSet[i] A) (hB : MeasurableSet[e'] B) :
    μ⟦A ∩ B | t⟧ =ᵐ[μ] μ⟦A | t⟧ * μ⟦B | t⟧ :=
  condProb_inter_ae_eq_mul' ht he hte (hi A hA) (he' B hB) (h_ind A hA)

end QuarticField.Squeeze
