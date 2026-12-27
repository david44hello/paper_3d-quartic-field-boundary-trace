-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SmearLimit
public import QuarticField.ChartObservation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology NNReal BoundedContinuousFunction

namespace QuarticField
namespace ReferenceSymmetry

variable {P Q : State} {I : Finset Test} {g : (↥I → ℝ) →ᵇ ℝ≥0}

/-- Finite-coordinate observations suffice to compare laws even when
we do not know a priori that the transformed law has a Sobolev realization. -/
def test (I : Finset Test) (g : (↥I → ℝ) →ᵇ ℝ≥0) (X : Field) : ℝ :=
  g (I.restrict X)

theorem measurable_test (I : Finset Test) (g : (↥I → ℝ) →ᵇ ℝ≥0) :
    Measurable (test I g) :=
  (NNReal.continuous_coe.comp g.continuous).measurable.comp (Finset.measurable_restrict I)

theorem test_bound (hg : ∀ x, g x ≤ 1) (X : Field) : |test I g X| ≤ 1 := by
  unfold test
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast hg _

theorem test_limit {X : ℕ → Field} {Y : Field}
    (h : ∀ f, Tendsto (fun n => X n f) atTop (𝓝 (Y f))) :
    Tendsto (fun n => test I g (X n)) atTop (𝓝 (test I g Y)) :=
  ((NNReal.continuous_coe.comp g.continuous).tendsto (I.restrict Y)).comp
    (show Tendsto (fun n => I.restrict (X n)) atTop (𝓝 (I.restrict Y)) from
      tendsto_pi_nhds.mpr fun i => h i.val)

theorem test_observable (hg : ∀ x, g x ≤ 1) : ContinuousObservable (test I g) :=
  ⟨measurable_test _ _, ⟨1,test_bound hg⟩, fun X Y hx hy h =>
    test_limit (X := X) (Y := Y) (fun f => h.test hx hy f)⟩

theorem le_of_tests (h : ∀ (I : Finset Test) (g : (↥I → ℝ) →ᵇ ℝ≥0), (∀ x, g x ≤ 1) →
    expectation P (test I g) ≤ expectation Q (test I g)) :
    P.toMeasure ≤ Q.toMeasure := by
  suffices hle : P.toMeasure ≤ (1:ℝ≥0) • Q.toMeasure by simpa only [one_smul] using hle
  refine DensityPass.le_of_finite fun I => DensityPass.le_of_continuous fun g hg => ?_
  have hr := Finset.measurable_restrict (X := fun _ : Test => ℝ) I
  have hm : Measurable (fun x : ↥I → ℝ => (g x : ℝ)) :=
    (NNReal.continuous_coe.comp g.continuous).measurable
  rw [integral_map hr.aemeasurable hm.aestronglyMeasurable,
    integral_map hr.aemeasurable hm.aestronglyMeasurable,NNReal.coe_one,one_mul]
  exact h I g hg

theorem eq_of_tests (h : ∀ (I : Finset Test) (g : (↥I → ℝ) →ᵇ ℝ≥0), (∀ x, g x ≤ 1) →
    expectation P (test I g) = expectation Q (test I g)) : P = Q :=
  ProbabilityMeasure.toMeasure_injective (le_antisymm
    (le_of_tests fun I g hg => (h I g hg).le)
    (le_of_tests fun I g hg => (h I g hg).ge))

variable {τ : Field → Field} {F : Field → ℝ}

theorem map_expectation (P : State) (ht : Measurable τ) (hf : Measurable F) :
    expectation (P.map τ) F = expectation P (F ∘ τ) := by
  rw [expectation,ProbabilityMeasure.toMeasure_map,integral_map ht.aemeasurable
    hf.aestronglyMeasurable]
  rfl

theorem map_of_tests (ht : Measurable τ)
    (h : ∀ (I : Finset Test) (g : (↥I → ℝ) →ᵇ ℝ≥0), (∀ x, g x ≤ 1) →
      expectation P (test I g ∘ τ) = expectation P (test I g)) :
    P.map τ = P := by
  refine eq_of_tests fun I g hg => ?_
  rw [map_expectation P ht (measurable_test _ _)]
  exact h I g hg

theorem expectation_of_map (ht : Measurable τ) (he : P.map τ = P) (hf : Measurable F) :
    expectation P (F ∘ τ) = expectation P F := by
  rw [← map_expectation P ht hf,he]

/-- Pull back only the finitely many coordinates in the test. -/
theorem composed (ht : Measurable τ) (hl : ∀ f, Weak.Local (fun X => τ X f))
    (hg : ∀ x, g x ≤ 1) : ContinuousObservable (test I g ∘ τ) := by
  refine ⟨(measurable_test _ _).comp ht,⟨1,fun X => test_bound hg (τ X)⟩,?_⟩
  intro X Y hx hy h
  exact test_limit (X := τ ∘ X) (Y := τ Y) (fun f => (hl f).2 X Y hx hy h)

end ReferenceSymmetry

open ReferenceSymmetry
variable {P : ℕ → State} {Q : State} {p : Parameters} {s : ℕ}

/-- A fixed measurable transformation persists in a local weak limit
if every transformed test coordinate is a continuous local observable
without the boundedness requirement. -/
theorem LocalWeak.map_symmetry (h : LocalWeak P Q) {τ : Field → Field}
    (ht : Measurable τ) (hl : ∀ f, Weak.Local (fun X => τ X f))
    (he : ∀ᶠ n in atTop, (P n).map τ = P n) : Q.map τ = Q := by
  refine map_of_tests ht fun I g hg => ?_
  exact tendsto_nhds_unique_of_eventuallyEq (h.2.2 _ (composed ht hl hg))
    (h.2.2 _ (test_observable hg))
    (he.mono fun _ hn => expectation_of_map ht hn (measurable_test I g))

theorem LocalWeak.translation (h : LocalWeak P Q) (z : Space)
    (he : ∀ᶠ n in atTop, (P n).map (translateField z) = P n) :
    Q.map (translateField z) = Q :=
  h.map_symmetry (measurable_translateField z)
    (fun f => SmearLimit.local_eval (translateTest z f)) he

theorem LocalWeak.invariant (h : LocalWeak P Q)
    (he : ∀ᶠ n in atTop, Invariant (P n)) : Invariant Q :=
  fun z => h.translation z (he.mono fun _ hn => hn z)

theorem LocalWeak.neg_symmetry (h : LocalWeak P Q)
    (he : ∀ᶠ n in atTop, (P n).map Neg.neg = P n) : Q.map Neg.neg = Q := by
  refine h.map_symmetry measurable_neg (fun f => ?_) he
  exact ⟨(measurable_pi_apply f).neg,fun _ _ hx hy hl => (hl.test hx hy f).neg⟩

namespace ReferenceSymmetry

theorem translated_field (n s : ℕ) (d : Site) (φ : Torus n s → ℝ) :
    translateField (point n d) (torusField n s φ) =
      torusField n s (fun i => φ (Critical.wrap n s d + i)) := by
  funext f
  let F := fun x : Site => f (point n x + -point n d) * φ (Critical.wrap n s x)
  change mesh n ^ 3 * (∑' x, F x) =
    mesh n ^ 3 * ∑' x, f (point n x) * φ (Critical.wrap n s d + Critical.wrap n s x)
  rw [← (Equiv.addRight d).tsum_eq F]
  refine congrArg (mesh n ^ 3 * ·) (tsum_congr fun x => ?_)
  have hw : Critical.wrap n s (x+d) = Critical.wrap n s d + Critical.wrap n s x := by
    ext; simp [Critical.wrap,add_comm]
  simp only [Equiv.coe_addRight,F,Recenter.add,add_neg_cancel_right,hw]

theorem negated_field (n s : ℕ) (φ : Torus n s → ℝ) :
    torusField n s (-φ) = -torusField n s φ := by
  funext f
  simp only [torusField,Pi.neg_apply,mul_neg,tsum_neg]

theorem torus_expectation (p : Parameters) (n s : ℕ) {F : Field → ℝ} (hf : Measurable F) :
    expectation (torusState p n s) F =
      ∫ φ, F (torusField n s φ) ∂(periodic p n s).toMeasure := by
  rw [expectation,torusState,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField _ _).aemeasurable hf.aestronglyMeasurable]

/-- A physical shift by any mesh vector is an exact permutation symmetry.
The side and the mesh are independent, and the applied field may be nonzero. -/
theorem torus_translation (p : Parameters) (n s : ℕ) (d : Site) :
    (torusState p n s).map (translateField (point n d)) = torusState p n s := by
  refine map_of_tests (measurable_translateField _) fun I g _ => ?_
  have hf := measurable_test I g
  rw [torus_expectation p n s (hf.comp (measurable_translateField _)),torus_expectation p n s hf]
  simp only [Function.comp_apply,translated_field]
  exact Recenter.periodic_translation p n s (Critical.wrap n s d) (test I g ∘ torusField n s)

theorem torus_neg (h0 : p.field = 0) (n s : ℕ) :
    (torusState p n s).map Neg.neg = torusState p n s := by
  refine map_of_tests measurable_neg fun I g _ => ?_
  have hf := measurable_test I g
  rw [torus_expectation p n s (hf.comp measurable_neg),torus_expectation p n s hf,
    SmearLimit.torus_zero h0]
  have h := Cut.flip_expect (interaction n adj) 0 (p.bare n) (mesh_pos n) p.positive
    (test I g ∘ torusField n s)
  simpa only [neg_zero,Function.comp_apply,negated_field] using h

theorem point_double (n : ℕ) (d : Site) : point (n+1) (d+d) = point n d := by
  funext i
  simp only [point,Pi.add_apply,Int.cast_add,mesh]
  rw [pow_succ _ (n+1)]
  ring

theorem refine_point {k n : ℕ} (hk : k ≤ n) (d : Site) :
    ∃ u : Site, point n u = point k d := by
  induction n, hk using Nat.le_induction with
  | base => exact ⟨d,rfl⟩
  | succ n _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u+u,(point_double n u).trans hu⟩

theorem offset_limit (z : Space) :
    Tendsto (fun k => point k (Recenter.offset k z)) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds he)] with n hn
  rw [dist_comm]
  exact (Recenter.close n z).trans_lt hn

/-- Along any refining sequence of meshes each fixed dyadic translation
eventually acts exactly, even with varying torus sides and parameters. -/
theorem dyadic_limit {n r : ℕ → ℕ} {params : ℕ → Parameters}
    (hn : Tendsto n atTop atTop)
    (hw : LocalWeak (fun j => torusState (params j) (n j) (r j)) Q)
    (k : ℕ) (d : Site) : Q.map (translateField (point k d)) = Q := by
  apply hw.translation
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with j hj
  obtain ⟨u,hu⟩ := refine_point hj d
  rw [← hu]
  exact torus_translation _ _ _ _

end ReferenceSymmetry

section Continuity
variable (continuous_smear_translation :
  ∀ (q : SobolevField) (f : Test), Continuous (fun z : Space => q.val (translateTest z f)))

include continuous_smear_translation

/-- Only continuity of a single translated smear in each Sobolev
realization is needed. Dominated convergence takes place under one
fixed law after passage to the mesh limit. -/
theorem ReferenceSymmetry.translated_limit (hq : FieldLaw Q)
    {I : Finset Test} {g : (↥I → ℝ) →ᵇ ℝ≥0} (hg : ∀ x, g x ≤ 1)
    {u : ℕ → Space} {z : Space} (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => expectation Q (test I g ∘ translateField (u k))) atTop
      (𝓝 (expectation Q (test I g ∘ translateField z))) := by
  obtain ⟨ν,hν⟩ := hq
  have hm (v : Space) := (measurable_test I g).comp (measurable_translateField v)
  have he (v : Space) := FieldLaw.integrate hν (hm v)
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => ((hm (u k)).comp measurable_subtypeVal).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs]
    exact test_bound hg (translateField (u k) q.val)
  · exact test_limit (X := fun k => translateField (u k) q.val)
      (Y := translateField z q.val)
      (fun f => ((continuous_smear_translation q f).tendsto z).comp hu)

theorem ReferenceSymmetry.invariant_of_dyadic (hq : FieldLaw Q)
    (hd : ∀ k d, Q.map (translateField (point k d)) = Q) : Invariant Q := by
  intro z
  refine map_of_tests (measurable_translateField z) fun I g hg => ?_
  refine tendsto_nhds_unique_of_eventuallyEq
    (translated_limit continuous_smear_translation hq hg (offset_limit z))
    tendsto_const_nhds (Eventually.of_forall fun k => ?_)
  exact expectation_of_map (measurable_translateField _) (hd k (Recenter.offset k z))
    (measurable_test I g)

/-- Applies directly to the growing tori of Section 7, including any
subsequence whose mesh tends to zero. No rate of side growth is needed. -/
theorem ReferenceSymmetry.torus_limit {n r : ℕ → ℕ} {params : ℕ → Parameters}
    (hn : Tendsto n atTop atTop)
    (hw : LocalWeak (fun j => torusState (params j) (n j) (r j)) Q) :
    Invariant Q ∧ ((∀ᶠ j in atTop, (params j).field = 0) → Q.map Neg.neg = Q) :=
  ⟨invariant_of_dyadic continuous_smear_translation hw.1 (dyadic_limit hn hw),
    fun h0 => hw.neg_symmetry (h0.mono fun j hj => torus_neg hj (n j) (r j))⟩

theorem Reference.invariant (h : Reference p s Q) : Invariant Q :=
  (torus_limit continuous_smear_translation (n := id) (r := fun _ => s)
    (params := fun _ => p) tendsto_id h.2).1

end Continuity

/-- Sign symmetry does not require the translation continuity hypothesis. -/
theorem Reference.neg_symmetry (h : Reference p s Q) (h0 : p.field = 0) :
    Q.map Neg.neg = Q :=
  h.2.neg_symmetry (Eventually.of_forall fun n => torus_neg h0 n s)

/-- Fixed reference volume, at arbitrary field for translation symmetry. -/
theorem Reference.symmetry (continuous_smear_translation :
    ∀ (q : SobolevField) (f : Test), Continuous (fun z : Space => q.val (translateTest z f)))
    (p : Parameters) (s : ℕ) (P : State) (h : Reference p s P) :
    Invariant P ∧ (p.field = 0 → P.map Neg.neg = P) :=
  ⟨h.invariant continuous_smear_translation,h.neg_symmetry⟩

/-- Transfer both symmetries from the eventual reference volumes to
their local weak limit. -/
theorem ReferenceSymmetry.reference_limit (continuous_smear_translation :
    ∀ (q : SobolevField) (f : Test), Continuous (fun z : Space => q.val (translateTest z f)))
    {sides : ℕ → ℕ} (href : ∀ᶠ j in atTop, Reference p (sides j) (P j)) (hw : LocalWeak P Q) :
    Invariant Q ∧ (p.field = 0 → Q.map Neg.neg = Q) :=
  ⟨hw.invariant (href.mono fun _ hj => hj.invariant continuous_smear_translation),
    fun h0 => hw.neg_symmetry (href.mono fun _ hj => hj.neg_symmetry h0)⟩

end QuarticField
end
