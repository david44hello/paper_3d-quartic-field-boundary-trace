-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SignPhases

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal

namespace QuarticField.WeightedPhases

variable {P : State} {Y w : Field → ℝ} {p : Parameters} {K : Specification}

/-- A real density before normalization. It may vanish on a set of positive mass. -/
structure Weight (P : State) (w : Field → ℝ) : Prop where
  nonneg : 0 ≤ᵐ[P.toMeasure] w
  integrable : Integrable w P.toMeasure
  positive : 0 < ∫ X, w X ∂P.toMeasure

namespace Weight

/-- The probability measure with density w divided by its mean. -/
def state (h : Weight P w) : State :=
  ⟨(ENNReal.ofReal (∫ X, w X ∂P.toMeasure))⁻¹ •
    P.toMeasure.withDensity (fun X => ENNReal.ofReal (w X)), by
      constructor
      rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h.positive).ne' ENNReal.ofReal_ne_top⟩

theorem toMeasure (h : Weight P w) :
    h.state.toMeasure = (ENNReal.ofReal (∫ X, w X ∂P.toMeasure))⁻¹ •
      P.toMeasure.withDensity (fun X => ENNReal.ofReal (w X)) := rfl

theorem ac (h : Weight P w) : h.state.toMeasure ≪ P.toMeasure :=
  (withDensity_absolutelyContinuous _ _).smul_left _

/-- Pull a density back along a measurable map, allowing a density
measurable only up to completion for the image measure. -/
private theorem map_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Field} (hT : Measurable T) {g : Field → ℝ≥0∞}
    (hg : AEMeasurable g (μ.map T)) :
    (μ.withDensity (g ∘ T)).map T = (μ.map T).withDensity g := by
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    Measure.restrict_map hT hA]
  exact (lintegral_map' (by rw [← Measure.restrict_map hT hA]; exact hg.restrict)
    hT.aemeasurable).symm

/-- Reweight the witnessing law on Sobolev fields by the pulled-back density. -/
theorem fieldLaw (h : Weight P w) (hp : FieldLaw P) : FieldLaw h.state := by
  obtain ⟨ν, rfl⟩ := hp
  let T : SobolevField → Field := Subtype.val
  let g := fun X => ENNReal.ofReal (w X)
  let ρ := (ENNReal.ofReal (∫ X, w X ∂(ν.map T).toMeasure))⁻¹ •
    ν.toMeasure.withDensity (g ∘ T)
  have hm : AEMeasurable g (ν.toMeasure.map T) :=
    h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he : ρ.map T = h.state.toMeasure := by
    unfold ρ
    rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable,
      map_density measurable_subtypeVal hm]
    rfl
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    have hu := congrArg (fun μ : Measure Field => μ univ) he
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at hu
    exact hu.trans measure_univ
  exact ⟨⟨ρ, hρ⟩, ProbabilityMeasure.toMeasure_injective he⟩

theorem locallyNormal (h : Weight P w) (hp : LocallyNormal p P) :
    LocallyNormal p h.state := by
  refine ⟨h.fieldLaw hp.1, ?_⟩
  intro U ho hb
  obtain ⟨s, T, hs, ht, hac⟩ := hp.2 U ho hb
  exact ⟨s, T, hs, ht, (h.ac.map (measurable_observe U)).trans hac⟩

theorem invariant (h : Weight P w) (hi : Invariant P)
    (hs : ∀ z, w ∘ translateField z =ᵐ[P.toMeasure] w) : Invariant h.state := by
  intro z
  have hz : P.toMeasure.map (translateField z) = P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hi z)
  let g := fun X => ENNReal.ofReal (w X)
  have hm : AEMeasurable g (P.toMeasure.map (translateField z)) := by
    rw [hz]
    exact h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg : g ∘ translateField z =ᵐ[P.toMeasure] g := by
    filter_upwards [hs z] with X hx
    exact congrArg ENNReal.ofReal hx
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, h.toMeasure,
    Measure.map_smul _ (measurable_translateField z).aemeasurable]
  exact congrArg (_ • ·) ((congrArg (Measure.map (translateField z))
    (withDensity_congr_ae hg.symm)).trans
      ((map_density (measurable_translateField z) hm).trans (by rw [hz])))

theorem integrable_state (h : Weight P w) {f : Field → ℝ}
    (hf : Integrable (w * f) P.toMeasure) : Integrable f h.state.toMeasure := by
  rw [h.toMeasure]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h.positive).ne')
  rw [integrable_withDensity_iff_integrable_smul₀'
    h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hf.congr ?_
  filter_upwards [h.nonneg] with X hx
  rw [ENNReal.toReal_ofReal hx]
  rfl

theorem integral_state (h : Weight P w) (f : Field → ℝ) :
    (∫ X, f X ∂h.state.toMeasure) =
      (∫ X, w X ∂P.toMeasure)⁻¹ * ∫ X, (w * f) X ∂P.toMeasure := by
  rw [h.toMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h.positive.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul₀
      h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.nonneg] with X hx
  rw [ENNReal.toReal_ofReal hx]
  rfl

theorem setIntegral_state (h : Weight P w) {A : Set Field} (ha : MeasurableSet A)
    (f : Field → ℝ) :
    (∫ X in A, f X ∂h.state.toMeasure) =
      (∫ X, w X ∂P.toMeasure)⁻¹ * ∫ X in A, (w * f) X ∂P.toMeasure := by
  rw [← integral_indicator ha, h.integral_state, ← integral_indicator ha]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun X => by by_cases hx : X ∈ A <;> simp [hx]

/-- Pulling an exterior density through conditional expectation transfers
the conditional law even where the density is unbounded or zero. -/
theorem condExp_state (h : Weight P w) {U : Set Space}
    (hw : AEStronglyMeasurable[regionSigma U] w P.toMeasure)
    {f : Field → ℝ} (hf : Integrable f P.toMeasure) (hwf : Integrable (w * f) P.toMeasure) :
    P.toMeasure[f | regionSigma U] =ᵐ[h.state.toMeasure]
      h.state.toMeasure[f | regionSigma U] := by
  have he := condExp_mul_of_aestronglyMeasurable_left hw hwf hf
  have hi := h.integrable_state (integrable_condExp.congr he)
  refine ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U) (h.integrable_state hwf)
    (fun _ _ _ => hi.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro A hA _
  rw [h.setIntegral_state (regionSigma_le U _ hA), h.setIntegral_state (regionSigma_le U _ hA)]
  exact congrArg (_ * ·) ((integral_congr_ae (ae_restrict_of_ae he.symm)).trans
    (setIntegral_condExp (regionSigma_le U) hwf hA))

theorem conditional (h : Weight P w) {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    (hp : conditionalLaw P D U γ k)
    (hw : AEStronglyMeasurable[regionSigma U] w P.toMeasure) :
    conditionalLaw h.state D U γ k := by
  intro A hA
  have hm := measurable_observe D hA
  refine (h.ac.ae_eq (hp A hA)).trans
    (h.condExp_state hw ((integrable_const _).indicator hm) ?_)
  refine (h.integrable.indicator hm).congr ?_
  exact ae_of_all _ fun X => by by_cases hx : X ∈ observe D ⁻¹' A <;> simp [hx]

theorem dlr (h : Weight P w) (hd : DLR p K P)
    (ht : ∀ D : Domain, AEStronglyMeasurable[regionSigma (exterior D.val)] w P.toMeasure) :
    DLR p K h.state :=
  ⟨h.locallyNormal hd.1, fun D => h.conditional (hd.2 D) (ht D)⟩

end Weight

/-- The negative part below is `positivePart (-Y)`. -/
def positivePart (Y : Field → ℝ) : Field → ℝ := Y ⊔ 0

theorem part_nonneg (Y : Field → ℝ) (X : Field) : 0 ≤ positivePart Y X :=
  le_max_right _ _

theorem part_memLp (hy : MemLp Y 2 P.toMeasure) :
    MemLp (positivePart Y) 2 P.toMeasure :=
  hy.sup (memLp_const 0)

theorem part_tail {U : Set Space} (ht : AEStronglyMeasurable[regionSigma U] Y P.toMeasure) :
    AEStronglyMeasurable[regionSigma U] (positivePart Y) P.toMeasure := by
  obtain ⟨v, hv, he⟩ := ht
  refine ⟨positivePart v, (hv.measurable.max measurable_const).stronglyMeasurable, ?_⟩
  filter_upwards [he] with X hx
  exact congrArg (fun t : ℝ => max t 0) hx

theorem part_shift (hs : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y) (z : Space) :
    positivePart Y ∘ translateField z =ᵐ[P.toMeasure] positivePart Y := by
  filter_upwards [hs z] with X hx
  exact congrArg (fun t : ℝ => max t 0) hx

private theorem parts (Y : Field → ℝ) (X : Field) :
    positivePart Y X + positivePart (-Y) X = |Y X| ∧
      positivePart Y X - positivePart (-Y) X = Y X := by
  change max (Y X) 0 + max (-Y X) 0 = |Y X| ∧ max (Y X) 0 - max (-Y X) 0 = Y X
  rcases le_total 0 (Y X) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

private theorem integral_flip (hs : P.map Neg.neg = P) (F : Field → ℝ) :
    (∫ X, F (-X) ∂P.toMeasure) = ∫ X, F X ∂P.toMeasure := by
  have hn : MeasurePreserving Neg.neg P.toMeasure P.toMeasure :=
    ⟨measurable_neg, congrArg ProbabilityMeasure.toMeasure hs⟩
  exact hn.integral_comp (MeasurableEquiv.neg Field).measurableEmbedding F

theorem equal_masses (hs : P.map Neg.neg = P) (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y) :
    (∫ X, positivePart Y X ∂P.toMeasure) = ∫ X, positivePart (-Y) X ∂P.toMeasure := by
  rw [← integral_flip hs (positivePart Y)]
  apply integral_congr_ae
  filter_upwards [hodd] with X hx
  exact congrArg (fun t : ℝ => max t 0) hx

/-- The even factor |Y| leaves each smear odd under field negation. -/
theorem abs_pair_zero (hs : P.map Neg.neg = P) (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y)
    (f : Test) : (∫ X, X f * |Y X| ∂P.toMeasure) = 0 := by
  have he : (∫ X, X f * |Y X| ∂P.toMeasure) = -(∫ X, X f * |Y X| ∂P.toMeasure) := by
    calc
      _ = ∫ X, (-X) f * |Y (-X)| ∂P.toMeasure :=
        (integral_flip hs (fun X => X f * |Y X|)).symm
      _ = ∫ X, -(X f * |Y X|) ∂P.toMeasure := by
        apply integral_congr_ae
        filter_upwards [hodd] with X hx
        change Y (-X) = -Y X at hx
        simp only [Pi.neg_apply, hx, abs_neg, neg_mul]
      _ = _ := integral_neg _
  linarith

theorem part_weights (hs : P.map Neg.neg = P) (hy : MemLp Y 2 P.toMeasure)
    (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure) :
    Weight P (positivePart Y) ∧ Weight P (positivePart (-Y)) := by
  have hp := (part_memLp hy).integrable (by norm_num)
  have hn := (part_memLp hy.neg).integrable (by norm_num)
  have habs : 0 < ∫ X, |Y X| ∂P.toMeasure := by
    have hsupp := (integral_pos_iff_support_of_nonneg (fun X => sq_nonneg (Y X))
      ((memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy)).mp hsecond
    refine (integral_pos_iff_support_of_nonneg (fun X => abs_nonneg (Y X))
      (hy.integrable (by norm_num)).abs).mpr ?_
    simpa only [Function.support, ne_eq, sq_eq_zero_iff, abs_eq_zero] using hsupp
  have hsum : 0 < (∫ X, positivePart Y X ∂P.toMeasure) +
      ∫ X, positivePart (-Y) X ∂P.toMeasure := by
    rw [← integral_add hp hn]
    simp_rw [show ∀ X, positivePart Y X + positivePart (-Y) X = |Y X| from fun X => (parts Y X).1]
    exact habs
  have he := equal_masses hs hodd
  exact ⟨⟨ae_of_all _ (part_nonneg Y), hp, by linarith⟩,
    ⟨ae_of_all _ (part_nonneg (-Y)), hn, by linarith⟩⟩

/-- The sum of the weighted smear integrals vanishes by symmetry,
and their difference is the pairing with Y. -/
theorem part_pair (hs : P.map Neg.neg = P) (hy : MemLp Y 2 P.toMeasure)
    (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y) (f : Test)
    (hx : MemLp (fun X : Field => X f) 2 P.toMeasure) :
    (∫ X, positivePart Y X * X f ∂P.toMeasure) = (∫ X, X f * Y X ∂P.toMeasure) / 2 ∧
    (∫ X, positivePart (-Y) X * X f ∂P.toMeasure) = -(∫ X, X f * Y X ∂P.toMeasure) / 2 := by
  have hp : Integrable (fun X : Field => positivePart Y X * X f) P.toMeasure :=
    (part_memLp hy).integrable_mul hx
  have hn : Integrable (fun X : Field => positivePart (-Y) X * X f) P.toMeasure :=
    (part_memLp hy.neg).integrable_mul hx
  have ha : (∫ X, positivePart Y X * X f ∂P.toMeasure) +
      (∫ X, positivePart (-Y) X * X f ∂P.toMeasure) = 0 := by
    rw [← integral_add hp hn]
    refine Eq.trans (integral_congr_ae ?_) (abs_pair_zero hs hodd f)
    exact ae_of_all _ fun X => by
      dsimp only
      rw [← add_mul, (parts Y X).1, mul_comm]
  have hd : (∫ X, positivePart Y X * X f ∂P.toMeasure) -
      (∫ X, positivePart (-Y) X * X f ∂P.toMeasure) = ∫ X, X f * Y X ∂P.toMeasure := by
    rw [← integral_sub hp hn]
    apply integral_congr_ae
    exact ae_of_all _ fun X => by
      dsimp only
      rw [← sub_mul, (parts Y X).2, mul_comm]
  constructor <;> linarith

/-- The positive mean is the second moment divided by twice the positive-part mass. -/
theorem opposite (hs : P.map Neg.neg = P) (hy : MemLp Y 2 P.toMeasure)
    (hx : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure)
    (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y)
    (hpair : ∀ f : Test, (∫ X, X f * Y X ∂P.toMeasure) =
      (∫ x, f x) * ∫ X, Y X ^ 2 ∂P.toMeasure)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure)
    (hp : Weight P (positivePart Y)) (hn : Weight P (positivePart (-Y))) :
    Opposite hp.state hn.state := by
  refine ⟨(∫ X, positivePart Y X ∂P.toMeasure)⁻¹ * ((∫ X, Y X ^ 2 ∂P.toMeasure) / 2),
    mul_pos (inv_pos.mpr hp.positive) (half_pos hsecond), ?_, ?_⟩
  · intro f
    refine ⟨hp.integrable_state ((part_memLp hy).integrable_mul (hx f)), ?_⟩
    rw [hp.integral_state]
    simp only [Pi.mul_apply, (part_pair hs hy hodd f (hx f)).1, hpair f]
    ring
  · intro f
    refine ⟨hn.integrable_state ((part_memLp hy.neg).integrable_mul (hx f)), ?_⟩
    rw [hn.integral_state, ← equal_masses hs hodd]
    simp only [Pi.mul_apply, (part_pair hs hy hodd f (hx f)).2, hpair f]
    ring

/-- Two translation-invariant DLR states from a single family of mixed moments.
No identity against arbitrary invariant random variables is needed. -/
theorem phases (hd : DLR p K P) (hi : Invariant P) (hs : P.map Neg.neg = P)
    (hy : MemLp Y 2 P.toMeasure)
    (hx : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure)
    (hshift : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y)
    (ht : ∀ D : Domain, AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure)
    (hodd : Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y)
    (hpair : ∀ f : Test, (∫ X, X f * Y X ∂P.toMeasure) =
      (∫ x, f x) * ∫ X, Y X ^ 2 ∂P.toMeasure)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure) :
    ∃ Q R, DLR p K Q ∧ DLR p K R ∧ Q ≠ R ∧ Invariant Q ∧ Invariant R ∧ Opposite Q R := by
  obtain ⟨hp, hn⟩ := part_weights hs hy hodd hsecond
  have hop := opposite hs hy hx hodd hpair hsecond hp hn
  have htneg (D : Domain) :
      AEStronglyMeasurable[regionSigma (exterior D.val)] (-Y) P.toMeasure := by
    obtain ⟨v, hv, he⟩ := ht D
    exact ⟨-v, hv.neg, he.neg⟩
  have hsneg : ∀ z, (-Y) ∘ translateField z =ᵐ[P.toMeasure] -Y := fun z => (hshift z).neg
  exact ⟨hp.state, hn.state, hp.dlr hd (fun D => part_tail (ht D)),
    hn.dlr hd (fun D => part_tail (htneg D)), hop.ne,
    hp.invariant hi (part_shift hshift), hn.invariant hi (part_shift hsneg), hop⟩

end QuarticField.WeightedPhases
end
