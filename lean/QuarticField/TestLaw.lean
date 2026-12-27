-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TraceKernel
public import QuarticField.ExteriorTests
public import QuarticField.Consistency

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
namespace Prediction

variable {D U : Set Space} {P : State} {γ : TraceMap} {K : Kernel Trace SobolevField}

def predict (K : Kernel Trace SobolevField) (F : Field → ℝ) (t : Trace) :=
  ∫ q, F q.val ∂K t

theorem predict_meas [IsMarkovKernel K] {F : Field → ℝ} (hf : Measurable F) :
    Measurable (predict K F) :=
  ((hf.comp measurable_subtypeVal).stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem predict_bound [IsMarkovKernel K] {F : Field → ℝ} {C : ℝ} (hb : ∀ X, |F X| ≤ C)
    (t : Trace) : |predict K F t| ≤ C := by
  simpa [predict] using norm_integral_le_of_norm_le_const (μ := K t)
    (f := fun q => F q.val) (C := C) (ae_of_all _ fun x => by simpa using hb x.val)

/-- It suffices to test the conditional prediction on the two finite sets
of smears. The interior ramp is smooth with bounded derivatives. -/
def Tested (P : State) (D U : Set Space) (γ : TraceMap) (K : Kernel Trace SobolevField) : Prop :=
  ∀ {n : ℕ} (f : Fin n → Test) (a : Fin n → ℝ) (k : ℕ),
    (∀ i, Orthants.Positive D (f i)) → ∀ H, ExteriorTests.Test01 U H →
    (∫ X, Ramp.cylinder f a k X * H X ∂P.toMeasure) =
      ∫ X, predict K (Ramp.cylinder f a k) (γ X) * H X ∂P.toMeasure

theorem exterior_event [IsMarkovKernel K] (hp : FieldLaw P) (hu : IsOpen U)
    (hm : Measurable γ) (test : Tested P D U γ K)
    {A : Set Field} (ha : MeasurableSet[regionSigma U] A)
    {n : ℕ} (f : Fin n → Test) (a : Fin n → ℝ) (k : ℕ)
    (hf : ∀ i, Orthants.Positive D (f i)) :
    (∫ X in A, Ramp.cylinder f a k X ∂P.toMeasure) =
      ∫ X in A, predict K (Ramp.cylinder f a k) (γ X) ∂P.toMeasure := by
  have hF := Ramp.admissible_cylinder (fun i => (hf i).2) a k
  have hG : Transition.TestBound (predict K (Ramp.cylinder f a k) ∘ γ) := by
    refine ⟨(predict_meas (PinOrder.meas hF)).comp hm,1,fun X => predict_bound ?_ _⟩
    intro Y
    have hb := Ramp.bounds a k Finset.univ (fun i => Y (f i))
    exact (abs_of_nonneg hb.1).le.trans hb.2
  have h₁ := ExteriorTests.events (ε := 0) hp hu (hF.integrable P) (hG.integrable _)
    (fun H hH => by rw [add_zero]; exact (test f a k hf H hH).le) A ha
  have h₂ := ExteriorTests.events (ε := 0) hp hu (hG.integrable _) (hF.integrable P)
    (fun H hH => by rw [add_zero]; exact (test f a k hf H hH).ge) A ha
  rw [add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

theorem ramp_limit {n : ℕ} (f : Fin n → Test) (a : Fin n → ℝ) (μ : Measure Field)
    [IsFiniteMeasure μ] :
    Tendsto (fun k => ∫ X, Ramp.cylinder f a k X ∂μ) atTop (𝓝 (μ.real (Ramp.event f a))) := by
  rw [← integral_indicator_one (Ramp.event_measurable f a)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
    (integrable_const 1) ?_ (ae_of_all _ fun X => ?_)
  · intro k
    have h : Measurable (fun X : Field => fun i => X (f i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (f i)
    exact ((Ramp.smooth a k Finset.univ).continuous.measurable.comp h).aestronglyMeasurable
  · intro k
    refine ae_of_all _ fun X => ?_
    have hb := Ramp.bounds a k Finset.univ (fun i => X (f i))
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg hb.1).le.trans hb.2
  · exact tendsto_const_nhds.congr' (EventuallyEq.symm (Ramp.eventually_indicator f a X))

theorem interior_events {μ ν : Measure Field} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (test : ∀ {n : ℕ} (f : Fin n → Test) (a : Fin n → ℝ) (k : ℕ),
      (∀ i, Orthants.Positive D (f i)) →
      (∫ X, Ramp.cylinder f a k X ∂μ) = ∫ X, Ramp.cylinder f a k X ∂ν)
    {E : Set Field} (he : MeasurableSet[Orthants.sigma D] E) :
    μ E = ν E := by
  have agree : ∀ S ∈ Orthants.events D, μ S = ν S := by
    rintro S ⟨n,f,a,hf,rfl⟩
    apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
    exact tendsto_nhds_unique_of_eventuallyEq (ramp_limit f a μ) (ramp_limit f a ν)
      (Eventually.of_forall fun k => test f a k hf)
  have top : univ ∈ Orthants.events D := by
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    ext X
    simp [Ramp.event]
  exact ext_on_measurableSpace_of_generate_finite _ _ agree (Orthants.sigma_le _) rfl
    (Orthants.piSystem D) (agree _ top) he

theorem pair_integral [IsMarkovKernel K] (hm : Measurable γ) (μ : Measure Field)
    [IsFiniteMeasure μ] {F : Field → ℝ} (hf : Transition.TestBound F) :
    (∫ Y, F Y ∂(μ ⊗ₘ K.comap γ hm).map (fun q => q.2.val)) =
      ∫ X, predict K F (γ X) ∂μ := by
  have hq : Measurable (fun q : Field × SobolevField => q.2.val) :=
    measurable_subtypeVal.comp measurable_snd
  rw [integral_map hq.aemeasurable hf.1.aestronglyMeasurable]
  obtain ⟨C,hc⟩ := hf.2
  have hi : Integrable (fun q : Field × SobolevField => F q.2.val)
      (μ ⊗ₘ K.comap γ hm) := Integrable.of_bound (hf.1.comp hq).aestronglyMeasurable C
    (ae_of_all _ fun q => by simpa using hc q.2.val)
  exact Measure.integral_compProd hi

theorem supported_events {μ ν : Measure Field} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hD : IsOpen D) (hμ : ∀ E F : Set Field, MeasurableSet E → MeasurableSet F →
      (∀ X : SobolevField, X.val ∈ E ↔ X.val ∈ F) → μ E = μ F)
    (hν : ∀ E F : Set Field, MeasurableSet E → MeasurableSet F →
      (∀ X : SobolevField, X.val ∈ E ↔ X.val ∈ F) → ν E = ν F)
    (test : ∀ {n : ℕ} (f : Fin n → Test) (a : Fin n → ℝ) (k : ℕ),
      (∀ i, Orthants.Positive D (f i)) →
      (∫ X, Ramp.cylinder f a k X ∂μ) = ∫ X, Ramp.cylinder f a k X ∂ν)
    {B : Set (Inside D)} (hb : MeasurableSet B) :
    μ (observe D ⁻¹' B) = ν (observe D ⁻¹' B) := by
  obtain ⟨read,hr,eq⟩ := Orthants.read_signed (Orthants.split_of_open hD)
  have agree (X : SobolevField) : X.val ∈ observe D ⁻¹' B ↔ X.val ∈ read ⁻¹' B := by
    simp only [mem_preimage,eq X]
  have h := Orthants.sigma_le D _ (hr hb)
  rw [hμ _ _ (measurable_observe D hb) h agree,hν _ _ (measurable_observe D hb) h agree]
  exact interior_events test (hr hb)

theorem map_support {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → SobolevField} (hf : Measurable f) (E F : Set Field)
    (he : MeasurableSet E) (hg : MeasurableSet F)
    (eq : ∀ X : SobolevField, X.val ∈ E ↔ X.val ∈ F) :
    μ.map (fun x => (f x).val) E = μ.map (fun x => (f x).val) F := by
  have hm : Measurable (fun x => (f x).val) := measurable_subtypeVal.comp hf
  rw [Measure.map_apply hm he,Measure.map_apply hm hg]
  exact congrArg μ (Set.ext fun x => eq (f x))

theorem rectangle [IsMarkovKernel K] (hp : FieldLaw P) (hd : IsOpen D) (hu : IsOpen U)
    (hm : Measurable γ) (test : Tested P D U γ K)
    {A : Set Field} (ha : MeasurableSet[regionSigma U] A)
    {B : Set (Inside D)} (hb : MeasurableSet B) :
    (∫ X in A, (TraceKernel.restrict D K (γ X)).real B ∂P.toMeasure) =
      ∫ X in A, (observe D ⁻¹' B).indicator (1 : Field → ℝ) X ∂P.toMeasure := by
  let μ := P.toMeasure.restrict A
  let ν := (μ ⊗ₘ K.comap γ hm).map (fun q => q.2.val)
  have hB := measurable_observe D hb
  have eq : μ (observe D ⁻¹' B) = ν (observe D ⁻¹' B) := by
    refine supported_events hd ?_ (map_support _ measurable_snd) ?_ hb
    · intro E F he hf e
      unfold μ
      rw [Measure.restrict_apply he,Measure.restrict_apply hf]
      obtain ⟨ρ,hρ⟩ := hp
      rw [← hρ,ProbabilityMeasure.toMeasure_map]
      exact map_support ρ.toMeasure (f := id) measurable_id _ _
        (he.inter (regionSigma_le U A ha)) (hf.inter (regionSigma_le U A ha))
        fun X => and_congr (e X) Iff.rfl
    · intro n f a k hf
      have ht : Transition.TestBound (Ramp.cylinder f a k) :=
        ⟨(ExteriorTests.Test01.ramp hf a k).basic.1,1,fun X => by
          have h := (ExteriorTests.Test01.ramp hf a k).basic.2 X
          exact (abs_of_nonneg h.1).le.trans h.2⟩
      exact (exterior_event hp hu hm test ha f a k hf).trans (pair_integral hm μ ht).symm
  let F : Field → ℝ := (observe D ⁻¹' B).indicator 1
  have ht : Transition.TestBound F := by
    refine ⟨measurable_one.indicator hB,1,fun X => ?_⟩
    by_cases h : X ∈ observe D ⁻¹' B <;> simp [F,h]
  calc
    _ = ∫ X, predict K F (γ X) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      change (TraceKernel.restrict D K (γ X)).real B = _
      rw [TraceKernel.restrict_apply,measureReal_def,Measure.map_apply (TraceKernel.observe_meas D) hb]
      have hi := integral_indicator_one (μ := K (γ X)) (TraceKernel.observe_meas D hb)
      refine Eq.trans hi.symm ?_
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp [F,Set.indicator]
    _ = ∫ Y, F Y ∂ν := (pair_integral hm μ ht).symm
    _ = _ := by
      change (∫ Y, F Y ∂ν) = ∫ Y, F Y ∂μ
      unfold F
      rw [integral_indicator_one hB,integral_indicator_one hB,measureReal_def,measureReal_def,eq]

/-- From the tested identity to the complete exterior conditional law.
Each interior event has its own exceptional null set on the raw product. -/
theorem conditional [IsMarkovKernel K] (hp : FieldLaw P) (hd : IsOpen D) (hu : IsOpen U)
    (hm : Measurable γ) (read : ReadFrom P U γ) (test : Tested P D U γ K) :
    conditionalLaw P D U γ (TraceKernel.restrict D K) := by
  intro B hb
  have : IsMarkovKernel (TraceKernel.restrict D K) := TraceKernel.restrict_markov D _
  let f := fun t => (TraceKernel.restrict D K t).real B
  have hf : Measurable f := ((TraceKernel.restrict D K).measurable_coe hb).ennreal_toReal
  have hi : Integrable (fun X => f (γ X)) P.toMeasure := by
    refine Integrable.of_bound (hf.comp hm).aestronglyMeasurable 1 (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f (γ X) from measureReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ])
  obtain ⟨v,hv,he⟩ := read
  refine ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U)
    ((integrable_const _).indicator (measurable_observe D hb))
    (fun _ _ _ => hi.integrableOn)
    (fun _ ha _ => rectangle hp hd hu hm test ha hb)
    ⟨fun X => f (v X),(hf.comp hv).stronglyMeasurable,?_⟩
  filter_upwards [he] with X hx
  exact congrArg f hx

end Prediction

end QuarticField
end
