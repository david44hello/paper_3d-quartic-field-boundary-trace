-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace QuarticField

namespace ColdProjection

/-- Total integral of a signed test. -/
def mass : Test →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x
  map_add' f g := by
    change (∫ x, f x + g x) = (∫ x, f x) + ∫ x, g x
    exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_smul' a f := by
    change (∫ x, a • f x) = a • ∫ x, f x
    exact integral_smul a (fun x => f x)

theorem mass_translate (z : Space) (f : Test) : mass (translateTest z f) = mass f :=
  integral_add_right_eq_self (μ := volume) (fun x => f x) (-z)

section Hilbert
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- No sign restriction on the tests is imposed here. -/
def unitSmears (S : Test →ₗ[ℝ] H) : Set H := S '' {f | mass f = 1}

theorem unitSmears_convex (S : Test →ₗ[ℝ] H) : Convex ℝ (unitSmears S) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b _ _ hab
  change mass f = 1 at hf
  change mass g = 1 at hg
  refine ⟨a • f + b • g, ?_, by simp⟩
  change mass (a • f + b • g) = 1
  simpa [map_add, map_smul, hf, hg, smul_eq_mul] using hab

/-- At a point represented by a unit test g this moves along the zero-mass
direction f - (mass f) • g. Continuity extends the move to the closure. -/
theorem perturb (S : Test →ₗ[ℝ] H) (f : Test) {y : H} (hy : y ∈ closure (unitSmears S)) :
    S f + (1 - mass f) • y ∈ closure (unitSmears S) := by
  have h : MapsTo (fun v => S f + (1 - mass f) • v) (unitSmears S) (unitSmears S) := by
    rintro _ ⟨g, hg, rfl⟩
    change mass g = 1 at hg
    refine ⟨f + (1 - mass f) • g, ?_, by simp⟩
    change mass (f + (1 - mass f) • g) = 1
    rw [map_add, map_smul, hg, smul_eq_mul, mul_one]
    ring
  exact h.closure (by fun_prop) hy

/-- The nearest point is fixed by every norm-preserving continuous map
sending the normalized smears into themselves. The variational inequality
at both signs of a perturbation determines all its pairings. -/
theorem closest [CompleteSpace H] (S : Test →ₗ[ℝ] H) {c : ℝ}
    (lower : ∀ f, mass f = 1 → c ≤ ‖S f‖ ^ 2) :
    ∃ y : H, c ≤ ‖y‖ ^ 2 ∧
      (∀ U : H → H, Continuous U → MapsTo U (unitSmears S) (unitSmears S) →
        ‖U y‖ = ‖y‖ → U y = y) ∧
      ∀ f, ⟪y, S f⟫ = mass f * ‖y‖ ^ 2 := by
  have ne : (unitSmears S).Nonempty :=
    ⟨_, Tests.unitBump 0 1 one_pos, (Tests.unitSmear_unitBump 0 1 one_pos).2, rfl⟩
  have cv := (unitSmears_convex S).closure
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne.closure
    isClosed_closure.isComplete cv 0
  have hp (v : H) (hv : v ∈ closure (unitSmears S)) : ‖y‖ ^ 2 ≤ ⟪y, v⟫ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp hmin v hv
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  refine ⟨y, ?_, ?_, ?_⟩
  · have sub : unitSmears S ⊆ {v : H | c ≤ ‖v‖ ^ 2} := by
      rintro _ ⟨f, hf, rfl⟩
      exact lower f hf
    exact closure_minimal sub (isClosed_le continuous_const (by fun_prop)) hy
  · intro U hU hmap he
    have h := hp (U y) (hmap.closure hU hy)
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := norm_sub_sq_real y (U y)
    rw [he] at hs
    nlinarith [norm_nonneg (y - U y)]
  · intro f
    have h (g : Test) : mass g * ‖y‖ ^ 2 ≤ ⟪y, S g⟫ := by
      have ha := hp _ (perturb S g hy)
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at ha
      linarith
    have hn := h (-f)
    rw [map_neg, map_neg, inner_neg_right, neg_mul] at hn
    exact le_antisymm (neg_le_neg_iff.mp hn) (h f)

end Hilbert

variable {P : State}

/-- A coordinate identity on genuine distributions descends to the field
law, without requiring a measurable set of simultaneous linearity. -/
private theorem field_eq (hP : FieldLaw P) {u v : Field → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (he : ∀ X, LocallyHMinus3 X → u X = v X) : u =ᵐ[P.toMeasure] v := by
  obtain ⟨ν, rfl⟩ := hP
  change ∀ᵐ X ∂(ν.map Subtype.val).toMeasure, u X = v X
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff measurable_subtypeVal.aemeasurable (measurableSet_eq_fun hu hv)]
  exact Eventually.of_forall fun X => he X.val X.property

abbrev Random (P : State) := Lp ℝ 2 P.toMeasure

/-- Evaluation is linear in the test as a map to equivalence classes. -/
def smear (hP : FieldLaw P) (h₂ : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure) :
    Test →ₗ[ℝ] Random P where
  toFun f := (h₂ f).toLp _
  map_add' f g := by
    have he := field_eq hP (measurable_pi_apply (f + g))
      ((measurable_pi_apply f).add (measurable_pi_apply g)) (fun X hX => hX.1 f g)
    refine Lp.ext ?_
    filter_upwards [(h₂ (f + g)).coeFn_toLp, (h₂ f).coeFn_toLp, (h₂ g).coeFn_toLp,
      Lp.coeFn_add ((h₂ f).toLp _) ((h₂ g).toLp _), he] with X hfg hf hg ha heq
    rw [hfg, ha, Pi.add_apply, hf, hg]
    exact heq
  map_smul' a f := by
    have he := field_eq hP (measurable_pi_apply (a • f))
      (measurable_const.mul (measurable_pi_apply f)) (fun X hX => hX.2.1 a f)
    refine Lp.ext ?_
    filter_upwards [(h₂ (a • f)).coeFn_toLp, (h₂ f).coeFn_toLp,
      Lp.coeFn_smul a ((h₂ f).toLp _), he] with X haf hf hs heq
    change ((h₂ (a • f)).toLp _) X = (a • (h₂ f).toLp _ : Random P) X
    rw [haf, hs, Pi.smul_apply, hf]
    exact heq

variable (hP : FieldLaw P) (h₂ : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure)

theorem coe_smear (f : Test) :
    ⇑(smear hP h₂ f) =ᵐ[P.toMeasure] (fun X : Field => X f) :=
  (h₂ f).coeFn_toLp

theorem norm_sq (Y : Random P) : ‖Y‖ ^ 2 = ∫ X, Y X ^ 2 ∂P.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem inner_smear (Y : Random P) (f : Test) :
    ⟪Y, smear hP h₂ f⟫ = ∫ X, X f * Y X ∂P.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_smear hP h₂ f] with X hX
  simp [RCLike.inner_apply, hX]

private theorem comp_smear {T : Field → Field}
    (hT : MeasurePreserving T P.toMeasure P.toMeasure) (f : Test) :
    ⇑(Lp.compMeasurePreserving T hT (smear hP h₂ f)) =ᵐ[P.toMeasure]
      (fun X => T X f) :=
  (Lp.coeFn_compMeasurePreserving _ hT).trans
    (hT.quasiMeasurePreserving.ae_eq_comp (coe_smear hP h₂ f))

private theorem preserves {T : Field → Field} (hm : Measurable T) (he : P.map T = P) :
    MeasurePreserving T P.toMeasure P.toMeasure :=
  ⟨hm, by rw [← ProbabilityMeasure.toMeasure_map, he]⟩

/-- Translation sends a normalized smear to the smear of the translated
test. The exceptional set for the resulting identity may depend on z. -/
theorem invariant_of_fixed (hinv : Invariant P) (Y : Random P)
    (fixed : ∀ U : Random P → Random P, Continuous U →
      MapsTo U (unitSmears (smear hP h₂)) (unitSmears (smear hP h₂)) →
      ‖U Y‖ = ‖Y‖ → U Y = Y) (z : Space) :
    ∀ᵐ X ∂P.toMeasure, Y (translateField z X) = Y X := by
  have ht := preserves (measurable_translateField z) (hinv z)
  let T : Random P →+ Random P := Lp.compMeasurePreserving (translateField z) ht
  have hm : MapsTo T (unitSmears (smear hP h₂)) (unitSmears (smear hP h₂)) := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨translateTest z f, (mass_translate z f).trans hf, ?_⟩
    exact Lp.ext ((coe_smear hP h₂ (translateTest z f)).trans
      (comp_smear hP h₂ ht f).symm)
  have he : T Y = Y := fixed T (Lp.isometry_compMeasurePreserving ht).continuous hm
    (Lp.norm_compMeasurePreserving Y ht)
  have ha : ⇑(T Y) =ᵐ[P.toMeasure] ⇑Y ∘ translateField z :=
    Lp.coeFn_compMeasurePreserving Y ht
  rw [he] at ha
  exact ha.symm

/-- Negation on fields, followed by negation on the observable, fixes
every test smear and acts isometrically on the whole space. -/
theorem odd_of_fixed (hsym : P.map (fun X : Field => -X) = P) (Y : Random P)
    (fixed : ∀ U : Random P → Random P, Continuous U →
      MapsTo U (unitSmears (smear hP h₂)) (unitSmears (smear hP h₂)) →
      ‖U Y‖ = ‖Y‖ → U Y = Y) :
    ∀ᵐ X ∂P.toMeasure, Y (-X) = -Y X := by
  have ht := preserves (T := fun X : Field => -X) measurable_neg hsym
  let T : Random P →+ Random P := Lp.compMeasurePreserving (fun X : Field => -X) ht
  have he (f : Test) : T (smear hP h₂ f) = -smear hP h₂ f := by
    refine Lp.ext ?_
    filter_upwards [comp_smear hP h₂ ht f, coe_smear hP h₂ f,
      Lp.coeFn_neg (smear hP h₂ f)] with X hc hf hn
    rw [hn, Pi.neg_apply, hf]
    exact hc
  have hm : MapsTo (fun v => -T v) (unitSmears (smear hP h₂)) (unitSmears (smear hP h₂)) := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf, by simp only [he, neg_neg]⟩
  have hc : Continuous T := (Lp.isometry_compMeasurePreserving ht).continuous
  have hfix : -T Y = Y := fixed _ hc.neg hm
    ((norm_neg _).trans (Lp.norm_compMeasurePreserving Y ht))
  have ha : ⇑(T Y) =ᵐ[P.toMeasure] ⇑Y ∘ (fun X : Field => -X) :=
    Lp.coeFn_compMeasurePreserving Y ht
  rw [neg_eq_iff_eq_neg.mp hfix] at ha
  exact ha.symm.trans (Lp.coeFn_neg Y)

/-- The measurable projection retains the uniform lower bound on signed
integral-one test smears. Translation invariance holds separately for
each displacement. -/
theorem exists_projection_ge (hP : FieldLaw P) (hinv : Invariant P)
    (hsym : P.map (fun X : Field => -X) = P)
    (h₂ : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure) {c : ℝ}
    (lower : ∀ f : Test, (∫ x, f x) = 1 → c ≤ ∫ X, X f ^ 2 ∂P.toMeasure) :
    ∃ Y : Field → ℝ, Measurable Y ∧ MemLp Y 2 P.toMeasure ∧
      c ≤ (∫ X, Y X ^ 2 ∂P.toMeasure) ∧
      (∀ z : Space, ∀ᵐ X ∂P.toMeasure, Y (translateField z X) = Y X) ∧
      (∀ᵐ X ∂P.toMeasure, Y (-X) = -Y X) ∧
      ∀ f : Test, (∫ X, X f * Y X ∂P.toMeasure) =
        (∫ x, f x) * ∫ X, Y X ^ 2 ∂P.toMeasure := by
  have hl (f : Test) (hf : mass f = 1) : c ≤ ‖smear hP h₂ f‖ ^ 2 := by
    rw [norm_sq]
    refine (lower f hf).trans_eq (integral_congr_ae ?_)
    filter_upwards [coe_smear hP h₂ f] with X hX
    rw [hX]
  obtain ⟨Y, hY, fixed, pair⟩ := closest (smear hP h₂) hl
  refine ⟨Y, (Lp.stronglyMeasurable Y).measurable, Lp.memLp Y, hY.trans_eq (norm_sq Y),
    invariant_of_fixed hP h₂ hinv Y fixed,
    odd_of_fixed hP h₂ hsym Y fixed, fun f => ?_⟩
  rw [← inner_smear hP h₂ Y f, ← norm_sq Y]
  exact pair f

/-- A strictly positive lower bound produces a nonzero invariant odd
observable with the prescribed covariance against every test. -/
theorem exists_projection (hP : FieldLaw P) (hinv : Invariant P)
    (hsym : P.map (fun X : Field => -X) = P)
    (h₂ : ∀ f : Test, MemLp (fun X : Field => X f) 2 P.toMeasure) {c : ℝ}
    (hc : 0 < c)
    (lower : ∀ f : Test, (∫ x, f x) = 1 → c ≤ ∫ X, X f ^ 2 ∂P.toMeasure) :
    ∃ Y : Field → ℝ, MemLp Y 2 P.toMeasure ∧
      0 < (∫ X, Y X ^ 2 ∂P.toMeasure) ∧
      (∀ z : Space, ∀ᵐ X ∂P.toMeasure, Y (translateField z X) = Y X) ∧
      (∀ᵐ X ∂P.toMeasure, Y (-X) = -Y X) ∧
      ∀ f : Test, (∫ X, X f * Y X ∂P.toMeasure) =
        (∫ x, f x) * ∫ X, Y X ^ 2 ∂P.toMeasure := by
  obtain ⟨Y, _, hY, hge, hrest⟩ := exists_projection_ge hP hinv hsym h₂ lower
  exact ⟨Y, hY, hc.trans_le hge, hrest⟩

end ColdProjection

end QuarticField
end
