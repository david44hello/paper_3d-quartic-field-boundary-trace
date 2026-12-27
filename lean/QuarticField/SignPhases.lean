-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TailConditioning
public import QuarticField.SurfaceTests
public import QuarticField.Orthants

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal

namespace QuarticField

/-- Distinct means can be detected on a single normalized test. -/
theorem Opposite.ne {P Q : State} (h : Opposite P Q) : P ≠ Q := by
  rintro rfl
  obtain ⟨m, hm, hp, hq⟩ := h
  let f := Tests.unitBump 0 1 one_pos
  have hu : UnitSmear f := Tests.unitSmear_unitBump 0 1 one_pos
  have he := (hp f).2.symm.trans (hq f).2
  rw [hu.2, mul_one, mul_one] at he
  linarith

/-- The invariant part of each smear is its spatial integral times Y.
This is the L² orthogonality formulation, with invariance taken almost
surely for each translation separately. -/
structure SmearProjection (P : State) (Y : Field → ℝ) : Prop where
  square : MemLp Y 2 P.toMeasure
  shift : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y
  smear : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure
  orthogonal : ∀ (f : Test) (Z : Field → ℝ), MemLp Z 2 P.toMeasure →
    (∀ z, Z ∘ translateField z =ᵐ[P.toMeasure] Z) →
    (∫ X, (X f - Y X * (∫ x, f x)) * Z X ∂P.toMeasure) = 0

namespace SmearProjection

variable {P : State} {Y : Field → ℝ} {p : Parameters} {K : Specification}

private theorem add_unit {g b : Test} (hg : ∀ x, 0 ≤ g x) (hb : UnitSmear b) :
    ∃ (a : ℝ) (u : Test), UnitSmear u ∧ g + b = a • u := by
  let a := ∫ x, (g + b) x
  have ha : 0 < a := by
    change 0 < ∫ x, g x + b x
    rw [integral_add (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport), hb.2]
    exact add_pos_of_nonneg_of_pos (integral_nonneg hg) one_pos
  refine ⟨a, a⁻¹ • (g + b), ⟨fun x => mul_nonneg (inv_nonneg.mpr ha.le)
    (add_nonneg (hg x) (hb.1 x)), ?_⟩, (smul_inv_smul₀ ha.ne' _).symm⟩
  change (∫ x, a⁻¹ * (g + b) x) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ ha.ne'

/-- Add the same unit bump to both parts before normalizing, so even
the zero test and one-signed tests need no exceptional cases. -/
theorem split_smear (hP : FieldLaw P) (f : Test) :
    ∃ (u v : Test) (a b : ℝ), UnitSmear u ∧ UnitSmear v ∧
      (∫ x, f x) = a - b ∧ (∀ᵐ X ∂P.toMeasure, X f = a * X u - b * X v) := by
  obtain ⟨g, k, hg, hk, hf⟩ := Orthants.split_of_open isOpen_univ f (subset_univ _)
  have hb := Tests.unitSmear_unitBump 0 1 one_pos
  obtain ⟨a, u, hu, he⟩ := add_unit hg.2 hb
  obtain ⟨b, v, hv, he'⟩ := add_unit hk.2 hb
  have hd : f = a • u - b • v := by rw [← he, ← he', add_sub_add_right_eq_sub, hf]
  refine ⟨u, v, a, b, hu, hv, ?_, ?_⟩
  · rw [hd]
    change (∫ x, a * u x - b * v x) = a - b
    rw [integral_sub ((u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).const_mul a)
      ((v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).const_mul b),
      integral_const_mul, integral_const_mul, hu.2, hv.2, mul_one, mul_one]
  · obtain ⟨ν, rfl⟩ := hP
    have hm : MeasurableSet {X : Field | X f = a * X u - b * X v} :=
      measurableSet_eq_fun (measurable_pi_apply f) (by fun_prop)
    apply (ae_map_iff measurable_subtypeVal.aemeasurable hm).mpr
    exact ae_of_all _ fun X => by
      have h := X.property.1 f (b • v)
      rw [show f + b • v = a • u by rw [hd, sub_add_cancel],
        X.property.2.1, X.property.2.1] at h
      exact eq_sub_iff_add_eq.mpr h.symm

/-- It is enough to identify the same projection for all nonnegative
normalized smears. The field law supplies linearity on each fixed pair. -/
theorem of_unit (hP : FieldLaw P) (hy : MemLp Y 2 P.toMeasure)
    (hshift : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y)
    (hi : ∀ f : Test, UnitSmear f → MemLp (fun X : Field => X f) 2 P.toMeasure)
    (ho : ∀ f : Test, UnitSmear f → ∀ Z : Field → ℝ, MemLp Z 2 P.toMeasure →
      (∀ z, Z ∘ translateField z =ᵐ[P.toMeasure] Z) →
      (∫ X, (X f - Y X) * Z X ∂P.toMeasure) = 0) : SmearProjection P Y := by
  refine ⟨hy, hshift, ?_, ?_⟩
  · intro f
    obtain ⟨u, v, a, b, hu, hv, _, he⟩ := split_smear hP f
    refine (memLp_congr_ae (f := fun X : Field => X f)
      (g := fun X => a * X u - b * X v) he).mpr ?_
    exact ((hi u hu).const_mul a).sub ((hi v hv).const_mul b)
  · intro f Z hz hzi
    obtain ⟨u, v, a, b, hu, hv, hf, he⟩ := split_smear hP f
    have hint (g : Test) (hg : UnitSmear g) :
        Integrable (fun X => (X g - Y X) * Z X) P.toMeasure :=
      ((hi g hg).sub hy).integrable_mul hz
    calc
      _ = ∫ X, a * ((X u - Y X) * Z X) - b * ((X v - Y X) * Z X) ∂P.toMeasure := by
        apply integral_congr_ae
        filter_upwards [he] with X hx
        rw [hx, hf]
        ring
      _ = 0 := by
        rw [integral_sub ((hint u hu).const_mul a) ((hint v hv).const_mul b),
          integral_const_mul, integral_const_mul, ho u hu Z hz hzi, ho v hv Z hz hzi]
        simp

/-- Testing the projection with the indicator of a Borel event of Y
works even when Y is only measurable up to completion. -/
theorem setIntegral_smear (h : SmearProjection P Y) {S : Set ℝ}
    (hS : MeasurableSet S) (f : Test) :
    (∫ X in Y ⁻¹' S, X f ∂P.toMeasure) =
      (∫ X in Y ⁻¹' S, Y X ∂P.toMeasure) * ∫ x, f x := by
  let A := Y ⁻¹' S
  have hA : NullMeasurableSet A P.toMeasure :=
    h.square.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage hS
  let Z := A.indicator (fun _ => (1 : ℝ))
  have hz : ∀ z, Z ∘ translateField z =ᵐ[P.toMeasure] Z := by
    intro z
    filter_upwards [h.shift z] with X hx
    change Y (translateField z X) = Y X at hx
    simp only [Z, A, Function.comp_apply, Set.indicator, mem_preimage, hx]
  have ho := h.orthogonal f Z ((memLp_const 1).indicator hA) hz
  rw [← integral_mul_const, ← sub_eq_zero,
    ← integral_sub ((h.smear f).integrable (by norm_num)).integrableOn
      ((h.square.integrable (by norm_num)).mul_const _).integrableOn,
    ← integral_indicator₀ hA]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_)) ho
  by_cases hx : X ∈ A <;> simp [Z, hx]

theorem hasMean (h : SmearProjection P Y) {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : 0 < P.toMeasure (Y ⁻¹' S)) :
    HasMean (conditionState P (Y ⁻¹' S) hpos)
      (∫ X, Y X ∂(conditionState P (Y ⁻¹' S) hpos).toMeasure) := by
  intro f
  refine ⟨((h.smear f).integrable (by norm_num)).integrableOn.smul_measure
    (ENNReal.inv_ne_top.mpr hpos.ne'), ?_⟩
  rw [conditionState_toMeasure, ProbabilityTheory.cond, integral_smul_measure,
    integral_smul_measure, h.setIntegral_smear hS f, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Field symmetry forces oddness of the projection. Its even part is
invariant, so testing orthogonality against that part kills its L² norm. -/
theorem odd (h : SmearProjection P Y) (hs : P.map Neg.neg = P) :
    Y ∘ Neg.neg =ᵐ[P.toMeasure] -Y := by
  have hn : MeasurePreserving Neg.neg P.toMeasure P.toMeasure :=
    ⟨measurable_neg, congrArg ProbabilityMeasure.toMeasure hs⟩
  let Z : Field → ℝ := fun X => Y X + Y (-X)
  have hz : MemLp Z 2 P.toMeasure := h.square.add (h.square.comp_measurePreserving hn)
  have hshift : ∀ z, Z ∘ translateField z =ᵐ[P.toMeasure] Z := by
    intro z
    filter_upwards [h.shift z, hn.quasiMeasurePreserving.ae_eq_comp (h.shift z)] with X h1 h2
    exact congrArg₂ (· + ·) h1 h2
  let f := Tests.unitBump 0 1 one_pos
  have hu : UnitSmear f := Tests.unitSmear_unitBump 0 1 one_pos
  let F : Field → ℝ := fun X => (X f - Y X) * Z X
  have hF : Integrable F P.toMeasure := ((h.smear f).sub h.square).integrable_mul hz
  have hFn : Integrable (fun X => F (-X)) P.toMeasure :=
    (((h.smear f).sub h.square).comp_measurePreserving hn).integrable_mul
      (hz.comp_measurePreserving hn)
  have hzero : (∫ X, F X ∂P.toMeasure) = 0 := by
    simpa only [hu.2, mul_one] using h.orthogonal f Z hz hshift
  have hflip : (∫ X, F (-X) ∂P.toMeasure) = 0 :=
    (hn.integral_comp (MeasurableEquiv.neg Field).measurableEmbedding F).trans hzero
  have hsq : (∫ X, Z X ^ 2 ∂P.toMeasure) = 0 := by
    calc
      _ = ∫ X, -(F X + F (-X)) ∂P.toMeasure := by
        apply integral_congr_ae
        exact ae_of_all _ fun X => by simp only [Z, F, Pi.neg_apply, neg_neg]; ring
      _ = 0 := by
        rw [integral_neg, integral_add hF hFn, hzero, hflip]
        simp
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun X => sq_nonneg (Z X))
    ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz)).mp hsq
  filter_upwards [he] with X hx
  exact eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp hx)

theorem symmetric (h : SmearProjection P Y) (hs : P.map Neg.neg = P) :
    P.toMeasure.map Y = P.toMeasure.map (-Y) := by
  have hn : MeasurePreserving Neg.neg P.toMeasure P.toMeasure :=
    ⟨measurable_neg, congrArg ProbabilityMeasure.toMeasure hs⟩
  rw [← Measure.map_congr (h.odd hs)]
  ext A hA
  have hm := h.square.aestronglyMeasurable.aemeasurable
  have hm' := (h.square.comp_measurePreserving hn).aestronglyMeasurable.aemeasurable
  rw [Measure.map_apply_of_aemeasurable hm hA, Measure.map_apply_of_aemeasurable hm' hA]
  have he := Measure.map_apply₀ hn.aemeasurable (s := Y ⁻¹' A)
    (by rw [hn.map_eq]; exact hm.nullMeasurableSet_preimage hA)
  rw [hn.map_eq] at he
  exact he

/-- Symmetry gives equality of the two masses and opposite first moments
before normalization. No assumption is made about the atom at zero. -/
theorem signs (h : SmearProjection P Y)
    (hsym : P.toMeasure.map Y = P.toMeasure.map (-Y)) :
    P.toMeasure (Y ⁻¹' Ioi 0) = P.toMeasure (Y ⁻¹' Iio 0) ∧
    (∫ X in Y ⁻¹' Ioi 0, Y X ∂P.toMeasure) =
      -(∫ X in Y ⁻¹' Iio 0, Y X ∂P.toMeasure) := by
  have hm := h.square.aestronglyMeasurable.aemeasurable
  have he : (-Y) ⁻¹' Ioi 0 = Y ⁻¹' Iio 0 := by ext X; simp
  constructor
  · rw [← Measure.map_apply_of_aemeasurable hm measurableSet_Ioi, hsym,
      Measure.map_apply_of_aemeasurable hm.neg measurableSet_Ioi, he]
  · have ht := congrArg (fun ν : Measure ℝ => ∫ y in Ioi 0, id y ∂ν) hsym
    rw [setIntegral_map measurableSet_Ioi measurable_id.aestronglyMeasurable hm,
      setIntegral_map measurableSet_Ioi measurable_id.aestronglyMeasurable hm.neg, he] at ht
    simpa only [id_eq, Pi.neg_apply, integral_neg] using ht

theorem sign_probabilities (h : SmearProjection P Y)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure)
    (hsym : P.toMeasure.map Y = P.toMeasure.map (-Y)) :
    0 < P.toMeasure (Y ⁻¹' Ioi 0) ∧ 0 < P.toMeasure (Y ⁻¹' Iio 0) := by
  have he := (h.signs hsym).1
  rw [← he, and_self]
  by_contra! hz
  have hnull := measure_union_null (nonpos_iff_eq_zero.mp hz)
    (he.symm.trans (nonpos_iff_eq_zero.mp hz))
  have hzero : (fun X => Y X ^ 2) =ᵐ[P.toMeasure] 0 := by
    apply ae_iff.mpr
    refine measure_mono_null ?_ hnull
    intro X hx
    simp only [mem_ofPred_eq, Pi.zero_apply, sq_eq_zero_iff] at hx
    exact (lt_or_gt_of_ne hx).symm
  exact hsecond.ne' ((integral_congr_ae hzero).trans (by simp))

theorem positive_mean (h : SmearProjection P Y) (hp : 0 < P.toMeasure (Y ⁻¹' Ioi 0)) :
    0 < ∫ X, Y X ∂(conditionState P (Y ⁻¹' Ioi 0) hp).toMeasure := by
  have hA := h.square.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
    (measurableSet_Ioi (a := (0 : ℝ)))
  rw [conditionState_toMeasure, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← integral_indicator₀ hA]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))) ?_
  refine (integral_pos_iff_support_of_nonneg ?_
    ((h.square.integrable (by norm_num)).indicator₀ hA)).mpr (hp.trans_le (measure_mono ?_))
  · intro X
    by_cases hx : X ∈ Y ⁻¹' Ioi 0
    · rw [indicator_of_mem hx]
      exact le_of_lt hx
    · simp [hx]
  · intro X hx
    rw [Function.mem_support, indicator_of_mem hx]
    exact ne_of_gt hx

theorem opposite (h : SmearProjection P Y)
    (hsym : P.toMeasure.map Y = P.toMeasure.map (-Y))
    (hp : 0 < P.toMeasure (Y ⁻¹' Ioi 0)) (hn : 0 < P.toMeasure (Y ⁻¹' Iio 0)) :
    Opposite (conditionState P (Y ⁻¹' Ioi 0) hp) (conditionState P (Y ⁻¹' Iio 0) hn) := by
  refine ⟨_, h.positive_mean hp, h.hasMean measurableSet_Ioi hp, ?_⟩
  have he : -(∫ X, Y X ∂(conditionState P (Y ⁻¹' Ioi 0) hp).toMeasure) =
      ∫ X, Y X ∂(conditionState P (Y ⁻¹' Iio 0) hn).toMeasure := by
    obtain ⟨heq, hneg⟩ := h.signs hsym
    simp only [conditionState_toMeasure, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, heq, hneg, mul_neg, neg_neg]
  rw [he]
  exact h.hasMean measurableSet_Iio hn

/-- The entire two-state conclusion in the cold branch of PhaseBoundary. -/
theorem phases (h : SmearProjection P Y) (hd : DLR p K P) (hi : Invariant P)
    (ht : ∀ D : Domain, AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure)
    (hsym : P.toMeasure.map Y = P.toMeasure.map (-Y)) :
    ∃ Q R, DLR p K Q ∧ DLR p K R ∧ Q ≠ R ∧ Invariant Q ∧ Invariant R ∧ Opposite Q R := by
  obtain ⟨hp, hn⟩ := h.sign_probabilities hsecond hsym
  obtain ⟨dp, ip⟩ := hd.condition_invariant_preimage hi ht h.shift measurableSet_Ioi hp
  obtain ⟨dn, ineg⟩ := hd.condition_invariant_preimage hi ht h.shift measurableSet_Iio hn
  have hop := h.opposite hsym hp hn
  exact ⟨_, _, dp, dn, hop.ne, ip, ineg, hop⟩

/-- It suffices that the original state be invariant under field negation. -/
theorem phases_of_symmetric (h : SmearProjection P Y) (hd : DLR p K P) (hi : Invariant P)
    (ht : ∀ D : Domain, AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure)
    (hsecond : 0 < ∫ X, Y X ^ 2 ∂P.toMeasure) (hs : P.map Neg.neg = P) :
    ∃ Q R, DLR p K Q ∧ DLR p K R ∧ Q ≠ R ∧ Invariant Q ∧ Invariant R ∧ Opposite Q R :=
  h.phases hd hi ht hsecond (h.symmetric hs)

end SmearProjection

end QuarticField
end
