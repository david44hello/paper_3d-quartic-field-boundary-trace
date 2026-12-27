-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FinitePrediction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open CommonTrace GridSurface Infrared RecoverSpin

variable {p : Parameters} {T Q P : State} {D : Domain} {s d : ℕ}
    {K W : Set Space} {γ : TraceMap} {fam : Set State} {f : ℕ → Test}

/-- Recover the lifted spins at the physical positions used in the
reference chart, even when the field is sampled in another volume. -/
def lifted (D : Domain) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ) (n : ℕ)
    (X : Field) (i : Fin d) :=
  smear (smears (Prediction.frontier_compact D) s (f (j i)) n)
    (fun x => X (spinTest n (Critical.coord x)) / mesh n ^ 3)

theorem lifted_meas (D : Domain) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ) (n : ℕ) :
    Measurable (lifted D s f j n) := by
  unfold lifted smear
  fun_prop

theorem lifted_ref (D : Domain) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ) (n : ℕ)
    (φ : Torus n s → ℝ) (i : Fin d) :
    lifted D s f j n (torusField n s φ) i =
      smear (smears (Prediction.frontier_compact D) s (f (j i)) n) φ := by
  simp only [lifted,one_site,Critical.wrap_coord]

theorem lifted_local (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (ho : IsOpen W) (hw : frontier D.val ⊆ W) :
    ∀ᶠ n in atTop, Measurable[regionSigma W] (lifted D s f j n) := by
  obtain ⟨V,hv,hv',hW,hk⟩ := exists_open_between_and_isCompact_closure
    (Prediction.frontier_compact D) ho hw
  filter_upwards [eventually_active_subset s (Prediction.frontier_compact D) hv hv',
    CommonTrace.inside hk ho hW] with n hn htest
  have hobs : Measurable[regionSigma W] (observe W) := Measurable.of_comap_le le_rfl
  let a (i) := smears (Prediction.frontier_compact D) s (f (j i)) n
  have eq (i) : (fun X => lifted D s f j n X i) =
      localSmear W n Critical.coord (a i) ∘ observe W := by
    funext X
    unfold lifted localSmear Function.comp smear a
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ active n s (frontier D.val)
    · rw [reading_observe (htest _ (subset_closure (hn x hx)))]
    · simp [smears,masses_inactive hx]
  let : MeasurableSpace Field := regionSigma W
  exact Measurable.of_eval fun i => by rw [eq]; exact (local_meas _ _ _ _).comp hobs

theorem compare_event {U V : State} {C ε : ℝ}
    (h : ∀ f : Inside W → ℝ, Measurable f → (∀ y, f y ∈ Icc 0 1) →
      Recenter.E W f U ≤ C * Recenter.E W f V + ε)
    {E : Set Field} (he : MeasurableSet[regionSigma W] E) :
    U.toMeasure.real E ≤ C * V.toMeasure.real E + ε := by
  obtain ⟨S,hs,rfl⟩ := he
  let H := S.indicator (1 : Inside W → ℝ)
  have hh : Measurable H := measurable_one.indicator hs
  have hb : ∀ y, H y ∈ Icc 0 1 := fun y => by by_cases hy : y ∈ S <;> simp [H,hy]
  have eq (P : State) : Recenter.E W H P = P.toMeasure.real (observe W ⁻¹' S) := by
    rw [← integral_indicator_one (measurable_observe W hs)]
    exact integral_congr_ae (ae_of_all _ fun X => by simp [H,Set.indicator])
  simpa only [eq] using h H hh hb

/-- Joint approximation of any finite list of smooth surface observations
on comparison volumes. Both open sides give the same limiting vector. -/
theorem approximated_elsewhere (carry : Carries D.val fam f γ) (hγ : Measurable γ)
    (hp : P ∈ fam) (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (ho : IsOpen W) (hw : frontier D.val ⊆ W)
    {L : ℕ → State} {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) {C : ℝ} (hc : 0 ≤ C)
    (cmp : ComparisonAt L (fun j => torusState p (a j) s) W C)
    {U : Set Space} (hU : U = D.val ∨ U = exterior D.val) (j : Fin d → ℕ) :
    ∃ u : Fin d → ℕ → Test, (∀ i, Approximates U (frontier D.val) (f (j i)) (u i)) ∧
      JointTrace.Approximated L P (lifted D s f j ∘ a)
        (fun X i => γ X (j i)) (fun r i => u i r) := by
  choose u hu using fun i => both_sides D.property.1 (SurfaceGrowth.surface_growth D.property)
    (f (j i)) U hU
  have hy : Measurable (fun X i => γ X (j i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ
  refine ⟨u,hu,fun n => (lifted_meas D s f j (a n)).aemeasurable, hy.aemeasurable,
    ?_,fun i => carry _ U hU _ (hu i) P hp⟩
  intro i δ hδ ε he
  let q := ε / (2 * (C+1))
  have hq' : 0 < q := by unfold q; positivity
  have bound : C * q + ε/2 ≤ ε := by
    have hh : 2*(C+1)*q = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  have ht := tilted_probability hk (h.gaussian p.mass) h.pair h.chart hq
    (smears_smooths D.property heat hk hs room small (hu i))
    (fun n X => lifted D s f j n X i)
    (fun n => (measurable_pi_apply i).comp (lifted_meas D s f j n))
    (fun n φ => lifted_ref D s f j n φ i) δ hδ q hq'
  filter_upwards [ht,(hu i).2.1 W ho (inter_subset_right.trans hw)] with r hr hr'
  filter_upwards [ha.eventually hr,cmp _ (half_pos he),
    ha.eventually (lifted_local s f j ho hw)] with l h₁ h₂ h₃
  have hm : MeasurableSet[regionSigma W] {X | δ < |lifted D s f j (a l) X i - X (u i r)|} := by
    let : MeasurableSpace Field := regionSigma W
    have obs : Measurable (observe W) := Measurable.of_comap_le le_rfl
    have hv : Measurable (fun X : Field => X (u i r)) :=
      (measurable_pi_apply (⟨u i r,hr'⟩ : ↥(regionTests W))).comp obs
    exact measurableSet_lt measurable_const (((measurable_pi_apply i).comp h₃).sub hv).abs
  exact (compare_event h₂ hm).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h₁ hc) le_rfl).trans bound)

theorem joint_boxes (carry : Carries D.val fam f γ) (hγ : Measurable γ)
    (hp : P ∈ fam) (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (enc : Encloses D.val s)
    {L : ℕ → State} {a : ℕ → ℕ} {B : ℕ → Finset Site} (ha : Exhausts a B)
    (hl : ∀ n, Mixture p (a n) (B n) (L n)) (hw : LocalWeak L P)
    (j : Fin d → ℕ) {F : Field → ℝ} (hf : ContinuousObservable F)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ z, |g z| ≤ M) :
    Tendsto (fun l => ∫ X, F X * g (lifted D s f j (a l) X) ∂(L l).toMeasure)
      atTop (𝓝 (∫ X, F X * g (fun i => γ X (j i)) ∂P.toMeasure)) := by
  obtain ⟨W,ho,_,hW,he,_⟩ := two_charts enc enc
  obtain ⟨C,hC,hcmp⟩ := compare_boxes h.spin h.comparison he ha hl
  obtain ⟨_,_,happ⟩ := approximated_elsewhere carry hγ hp h heat hk hs room small hq ho hW
    ha.1 hC hcmp (Or.inl rfl) j
  exact JointTrace.product hw happ hf hg hb

theorem joint_reference (carry : Carries D.val fam f γ) (hγ : Measurable γ)
    (hp : P ∈ fam) (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (enc : Encloses D.val s)
    {t : ℕ} (enct : Encloses D.val t) (ref : Reference p t P)
    (j : Fin d → ℕ) {F : Field → ℝ} (hf : ContinuousObservable F)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ z, |g z| ≤ M) :
    Tendsto (fun n => ∫ X, F X * g (lifted D s f j n X) ∂(torusState p n t).toMeasure)
      atTop (𝓝 (∫ X, F X * g (fun i => γ X (j i)) ∂P.toMeasure)) := by
  obtain ⟨W,ho,_,hW,he,het⟩ := two_charts enc enct
  obtain ⟨C,hC,hcmp⟩ := compare_tori h.spin h.comparison he het
  obtain ⟨_,_,happ⟩ := approximated_elsewhere carry hγ hp h heat hk hs room small hq ho hW
    tendsto_id hC hcmp (Or.inl rfl) j
  exact JointTrace.product ref.2 happ hf hg hb

end Prediction

end QuarticField
end
