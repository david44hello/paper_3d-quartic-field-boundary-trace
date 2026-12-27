-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Retention

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace QuarticField.GlueKernel

variable {D U : Set Space} {P : State} {γ : TraceMap} {k : InteriorKernel D}
  {G : Inside D × Inside U → SobolevField}

/-- Draw an interior from the supplied trace and retain the second input. -/
def jointAt (U : Set Space) (k : InteriorKernel D) :
    Kernel (Trace × Inside U) (Inside D × Inside U) :=
  k.comap Prod.fst measurable_fst ×ₖ Kernel.deterministic Prod.snd measurable_snd

def joint (U : Set Space) (γ : TraceMap) (k : InteriorKernel D) :
    Kernel Field (Inside D × Inside U) :=
  jointAt U k ∘ₖ Kernel.id.map (fun X => (γ X, observe U X))

/-- The kernel is fixed before choosing any input law or its realization. -/
def transition (G : Inside D × Inside U → SobolevField) (γ : TraceMap) (k : InteriorKernel D) :
    Kernel Field Field :=
  (joint U γ k).map (Subtype.val ∘ G)

theorem joint_eq (U : Set Space) (hγ : Measurable γ) (k : InteriorKernel D) (X : Field) :
    joint U γ k X = jointAt U k (γ X, observe U X) := by
  have hm : Measurable (fun X => (γ X, observe U X)) := hγ.prodMk (measurable_observe U)
  rw [joint, ← Kernel.deterministic_comp_eq_map hm, Kernel.comp_id,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]

theorem joint_apply (U : Set Space) (hγ : Measurable γ) (k : InteriorKernel D)
    [IsMarkovKernel k] (X : Field) :
    joint U γ k X = (k (γ X)).prod (Measure.dirac (observe U X)) := by
  rw [joint_eq U hγ, jointAt, Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply]

theorem transition_apply (hG : Measurable G) (hγ : Measurable γ) (k : InteriorKernel D)
    [IsMarkovKernel k] (X : Field) :
    transition G γ k X = (k (γ X)).map (fun x => (G (x, observe U X)).val) := by
  have hx : Measurable (fun x : Inside D => (x, observe U X)) := measurable_id.prodMk measurable_const
  rw [transition, Kernel.map_apply _ (measurable_subtypeVal.comp hG), joint_apply U hγ,
    Measure.prod_dirac, Measure.map_map (measurable_subtypeVal.comp hG) hx]
  rfl

theorem markov (hG : Measurable G) (hγ : Measurable γ) (k : InteriorKernel D)
    [IsMarkovKernel k] : IsMarkovKernel (transition G γ k) := by
  constructor
  intro X
  rw [transition_apply hG hγ]
  constructor
  have hm : Measurable (fun x => (G (x,observe U X)).val) :=
    (measurable_subtypeVal.comp hG).comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]

theorem output (hG : Measurable G) (hγ : Measurable γ) (k : InteriorKernel D)
    [IsMarkovKernel k] (X : Field) :
    ∃ ν : ProbabilityMeasure SobolevField, ν.toMeasure.map Subtype.val = transition G γ k X := by
  let g := fun x => G (x, observe U X)
  have hg : Measurable g := hG.comp (measurable_id.prodMk measurable_const)
  have hp : IsProbabilityMeasure ((k (γ X)).map g) := by
    constructor
    rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]
  refine ⟨⟨_,hp⟩,?_⟩
  change ((k (γ X)).map g).map Subtype.val = _
  rw [Measure.map_map measurable_subtypeVal hg, transition_apply hG hγ]
  rfl

variable [IsMarkovKernel k]

/-- Integrate one conditional probability on an exterior event. -/
private theorem rectangle (hc : conditionalLaw P D U γ k)
    {B : Set (Inside D)} (hB : MeasurableSet B)
    {S : Set Field} (hS : MeasurableSet[regionSigma U] S) :
    (∫⁻ X in S, k (γ X) B ∂P.toMeasure) = P.toMeasure ((observe D ⁻¹' B) ∩ S) := by
  have hm := measurable_observe D hB
  have hf : Integrable ((observe D ⁻¹' B).indicator fun _ => (1 : ℝ)) P.toMeasure :=
    (integrable_const _).indicator hm
  have hi : Integrable (fun X => (k (γ X)).real B) P.toMeasure :=
    integrable_condExp.congr (hc B hB).symm
  have he : (∫ X in S, (k (γ X)).real B ∂P.toMeasure) =
      ∫ X in S, (observe D ⁻¹' B).indicator (1 : Field → ℝ) X ∂P.toMeasure :=
    (integral_congr_ae (ae_restrict_of_ae (hc B hB))).trans
      (setIntegral_condExp (regionSigma_le U) hf hS)
  rw [integral_indicator_one hm, measureReal_restrict_apply hm] at he
  have ht := ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := S))
    (ae_of_all _ fun _ => measureReal_nonneg)
  rw [he, ofReal_measureReal] at ht
  exact (lintegral_congr fun X => (ofReal_measureReal (μ := k (γ X)) (s := B)).symm).trans ht.symm

def restrictions (D U : Set Space) (X : Field) := (observe D X, observe U X)

def assemble (D U : Set Space) (q : Field × Inside D) := (q.2, observe U q.1)

theorem restrictions_meas (D U : Set Space) : Measurable (restrictions D U) :=
  (measurable_observe D).prodMk (measurable_observe U)

theorem assemble_meas (D U : Set Space) : Measurable (assemble D U) :=
  measurable_snd.prodMk ((measurable_observe U).comp measurable_fst)

/-- On each exterior event the resampled pair of restrictions has the same
law as the original pair. The identity holds on the whole product sigma field. -/
theorem joint_law (hγ : Measurable γ) (hc : conditionalLaw P D U γ k)
    {A : Set Field} (hA : MeasurableSet[regionSigma U] A) :
    ((P.toMeasure.restrict A) ⊗ₘ (k.comap γ hγ)).map (assemble D U) =
      (P.toMeasure.restrict A).map (restrictions D U) := by
  apply Measure.ext_prod
  intro B C hB hC
  have hC' : MeasurableSet[regionSigma U] (observe U ⁻¹' C) := ⟨C,hC,rfl⟩
  have eq₁ : assemble D U ⁻¹' (B ×ˢ C) = (observe U ⁻¹' C) ×ˢ B := by
    ext q
    exact and_comm
  have eq₂ : restrictions D U ⁻¹' (B ×ˢ C) = (observe D ⁻¹' B) ∩ (observe U ⁻¹' C) := rfl
  rw [Measure.map_apply (assemble_meas D U) (hB.prod hC),
    Measure.map_apply (restrictions_meas D U) (hB.prod hC), eq₁, eq₂,
    Measure.compProd_apply_prod (measurable_observe U hC) hB,
    Measure.restrict_restrict (measurable_observe U hC),
    Measure.restrict_apply ((measurable_observe D hB).inter (measurable_observe U hC)),
    Set.inter_assoc]
  exact rectangle hc hB (hC'.inter hA)

private theorem recover_test (hG : Measurable G)
    {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (hrec : ∀ᵐ X ∂ν.toMeasure, G (observe D X.val, observe U X.val) = X)
    {f : Field → ℝ} (hf : Measurable f) :
    ∀ᵐ X ∂P.toMeasure, f (G (restrictions D U X)).val = f X := by
  have hm : Measurable (fun X => f (G (restrictions D U X)).val) :=
    hf.comp (measurable_subtypeVal.comp (hG.comp (restrictions_meas D U)))
  rw [← hν,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_subtypeVal.aemeasurable (measurableSet_eq_fun hm hf)).mpr
  filter_upwards [hrec] with X hx
  exact congrArg (fun Y : SobolevField => f Y.val) hx

/-- The glued kernel preserves the integral of every bounded test on each
exterior event. Reconstruction is used only on the given realization. -/
theorem test_integral (hG : Measurable G) (hγ : Measurable γ)
    (hc : conditionalLaw P D U γ k)
    {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (hrec : ∀ᵐ X ∂ν.toMeasure, G (observe D X.val, observe U X.val) = X)
    {f : Field → ℝ} (hf : Transition.TestBound f)
    {A : Set Field} (hA : MeasurableSet[regionSigma U] A) :
    (∫ X in A, ∫ Y, f Y ∂transition G γ k X ∂P.toMeasure) =
      ∫ X in A, f X ∂P.toMeasure := by
  let μ := P.toMeasure.restrict A
  let L := k.comap γ hγ
  let g := fun q => f (G q).val
  have hg : Measurable g := hf.1.comp (measurable_subtypeVal.comp hG)
  obtain ⟨M,hb⟩ := hf.2
  have hi : Integrable (g ∘ assemble D U) (μ ⊗ₘ L) :=
    Integrable.of_bound (hg.comp (assemble_meas D U)).aestronglyMeasurable M
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have he : (μ ⊗ₘ L).map (assemble D U) = μ.map (restrictions D U) := joint_law hγ hc hA
  calc
    _ = ∫ X, ∫ x, (g ∘ assemble D U) (X,x) ∂L X ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      have hx : Measurable (fun x => (G (x,observe U X)).val) :=
        (measurable_subtypeVal.comp hG).comp (measurable_id.prodMk measurable_const)
      change (∫ Y, f Y ∂transition G γ k X) = ∫ x, (g ∘ assemble D U) (X,x) ∂L X
      rw [transition_apply hG hγ, integral_map hx.aemeasurable hf.1.aestronglyMeasurable]
      rfl
    _ = ∫ q, (g ∘ assemble D U) q ∂μ ⊗ₘ L := (Measure.integral_compProd hi).symm
    _ = ∫ y, g y ∂(μ ⊗ₘ L).map (assemble D U) :=
      (integral_map (assemble_meas D U).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ X, g (restrictions D U X) ∂μ := by
      rw [he, integral_map (restrictions_meas D U).aemeasurable hg.aestronglyMeasurable]
    _ = _ := integral_congr_ae (ae_restrict_of_ae (recover_test hG hν hrec hf.1))

/-- A trace version measurable from the exterior gives the required
exterior-measurable version of the kernel integral. -/
private theorem test_measurable (hG : Measurable G) (hγ : Measurable γ)
    (hr : ReadFrom P U γ) (k : InteriorKernel D) {f : Field → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable[regionSigma U] (fun X => ∫ Y, f Y ∂transition G γ k X) P.toMeasure := by
  obtain ⟨v,hv,he⟩ := hr
  let Q := (jointAt U k).map (Subtype.val ∘ G)
  let a := fun t => ∫ Y, f Y ∂Q t
  have ha : Measurable a := (hf.stronglyMeasurable.integral_kernel (κ := Q)).measurable
  have ho : Measurable[regionSigma U] (observe U) := Measurable.of_comap_le le_rfl
  refine ⟨fun X => a (v X, observe U X), (ha.comp (hv.prodMk ho)).stronglyMeasurable, ?_⟩
  filter_upwards [he] with X hx
  change (∫ Y, f Y ∂transition G γ k X) = ∫ Y, f Y ∂Q (v X, observe U X)
  unfold transition Q
  rw [Kernel.map_apply _ (measurable_subtypeVal.comp hG), joint_eq U hγ,
    Kernel.map_apply _ (measurable_subtypeVal.comp hG),hx]

theorem test_identity (hG : Measurable G) (hγ : Measurable γ)
    (hr : ReadFrom P U γ) (hc : conditionalLaw P D U γ k)
    {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (hrec : ∀ᵐ X ∂ν.toMeasure, G (observe D X.val, observe U X.val) = X) :
    resamples P U (transition G γ k) := by
  have : IsMarkovKernel (transition G γ k) := markov hG hγ k
  intro f hf hb
  have ht : Transition.TestBound f := ⟨hf,hb⟩
  exact ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U) (ht.integrable P.toMeasure)
    (fun _ _ _ => ((ht.eval (R := transition G γ k)).integrable P.toMeasure).integrableOn)
    (fun _ hA _ => test_integral hG hγ hc hν hrec ht hA)
    (test_measurable hG hγ hr k hf)

/-- Recover the whole interior marginal outside one exceptional set.
The two kernels are determined by a countable code on genuine restrictions. -/
theorem ae_interior (hγ : Measurable γ) (hc : conditionalLaw P D U γ k)
    (hs : ∀ t, ∃ ρ : ProbabilityMeasure SobolevField,
      ρ.toMeasure.map (fun X => observe D X.val) = k t)
    {R : Kernel Field Field} [IsMarkovKernel R]
    (ho : ∀ X, ∃ ρ : ProbabilityMeasure SobolevField, ρ.toMeasure.map Subtype.val = R X)
    (hr : resamples P U R) :
    ∀ᵐ X ∂P.toMeasure, (R X).map (observe D) = k (γ X) := by
  let K := R.map (observe D)
  let L := k.comap γ hγ
  have hK (X : Field) : K X = (R X).map (observe D) := Kernel.map_apply R (measurable_observe D) X
  have hL (X : Field) : L X = k (γ X) := Kernel.comap_apply k hγ X
  have : IsMarkovKernel K := by
    constructor
    intro X
    rw [hK]
    constructor
    rw [Measure.map_apply (measurable_observe D) MeasurableSet.univ,preimage_univ,measure_univ]
  let t : ↥(regionTests D) → Test := Subtype.val
  obtain ⟨enc,dec,he,hd,hrec⟩ := Coordinates.recover t ⟨⟨0,by simp [regionTests]⟩,rfl⟩
  have ek : K.map (dec ∘ enc) = K := by
    apply Coordinates.map_recover t he hd hrec
    intro X
    obtain ⟨ρ,hρ⟩ := ho X
    refine ⟨ρ,?_⟩
    rw [hK, ← hρ, Measure.map_map (measurable_observe D) measurable_subtypeVal]
    rfl
  have el : L.map (dec ∘ enc) = L :=
    Coordinates.map_recover t he hd hrec (fun X => hs (γ X))
  have eq : K =ᵐ[P.toMeasure] L := by
    refine Coordinates.ae_kernel_eq enc dec he hd ek el ?_
    intro B hB
    have hm := measurable_observe D hB
    let f := (observe D ⁻¹' B).indicator (fun _ => (1 : ℝ))
    have hf : Transition.TestBound f := by
      refine ⟨measurable_const.indicator hm,1,fun X => ?_⟩
      by_cases hX : X ∈ observe D ⁻¹' B <;> simp [f,hX]
    filter_upwards [(hr f hf.1 hf.2).trans (hc B hB).symm] with X hx
    rw [hK,hL,Measure.map_apply (measurable_observe D) hB]
    apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
    change (∫ Y, (observe D ⁻¹' B).indicator (1 : Field → ℝ) Y ∂R X) = (k (γ X)).real B at hx
    rwa [integral_indicator_one hm] at hx
  filter_upwards [eq] with X hx
  rwa [← hK, ← hL]

/-- A common measurable gluing map and trace kernel define the same
transition for every law satisfying these reconstruction and conditional identities. -/
theorem law (hG : Measurable G) (hγ : Measurable γ) (hr : ReadFrom P U γ)
    (hs : ∀ t, ∃ ρ : ProbabilityMeasure SobolevField,
      ρ.toMeasure.map (fun X => observe D X.val) = k t)
    (hc : conditionalLaw P D U γ k)
    {ν : ProbabilityMeasure SobolevField} (hν : ν.map Subtype.val = P)
    (hrec : ∀ᵐ X ∂ν.toMeasure, G (observe D X.val, observe U X.val) = X) :
    resamplingLaw P D U γ k (transition G γ k) := by
  have hm := markov hG hγ k
  have ho := output hG hγ k
  have ht := test_identity hG hγ hr hc hν hrec
  exact ⟨hm,ho,ae_interior hγ hc hs ho ht,ht⟩

end QuarticField.GlueKernel
end
