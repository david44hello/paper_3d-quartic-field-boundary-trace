-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinInterval
public import QuarticField.MixtureField
public import QuarticField.OrderLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology

namespace QuarticField.GrowingApprox
open Buffered

variable {p : Parameters} {n s R : ℕ} {F : Field → ℝ} {M : ℝ}

def rawPins (fit : TorusChart.Fits n s (cube n R)) (φ : Torus n s → ℝ) :
    Pins (cube n R) := fun j => φ (TorusChart.layer fit j).val

/-- Keep the exterior pins on the good event and otherwise replace all of them by zero. -/
def safePins (fit : TorusChart.Fits n s (cube n R)) (φ : Torus n s → ℝ) :
    Pins (cube n R) := if φ ∈ TorusChart.event fit then rawPins fit φ else 0

theorem measurable_rawPins (fit : TorusChart.Fits n s (cube n R)) :
    Measurable (rawPins fit) :=
  Measurable.of_eval fun j => measurable_pi_apply (TorusChart.layer fit j).val

theorem measurable_safePins (fit : TorusChart.Fits n s (cube n R)) :
    Measurable (safePins fit) :=
  Measurable.ite (TorusChart.event_meas fit) (measurable_rawPins fit) measurable_const

theorem safe_admissible (fit : TorusChart.Fits n s (cube n R)) (φ : Torus n s → ℝ) :
    admissible n (B := cube n R) (safePins fit φ) := by
  unfold safePins
  split_ifs with h
  · exact h
  · intro j
    simp [inv_nonneg.mpr (mesh_pos n).le]

/-- This particular pin distribution does not depend on the observable. -/
def pinLaw (p : Parameters) (fit : TorusChart.Fits n s (cube n R)) :
    ProbabilityMeasure (Pins (cube n R)) :=
  (periodic p n s).map (safePins fit)

def approximation (p : Parameters) (fit : TorusChart.Fits n s (cube n R)) : State :=
  Mixture.state p n (cube n R) (pinLaw p fit)

theorem mixture (p : Parameters) (fit : TorusChart.Fits n s (cube n R)) :
    Mixture p n (cube n R) (approximation p fit) := by
  apply Mixture.of_pins
  have hm : MeasurableSet {η : Pins (cube n R) | admissible n (B := cube n R) η} := by
    unfold admissible
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _).abs measurable_const
  exact (ae_map_iff (measurable_safePins fit).aemeasurable hm).mpr
    (ae_of_all _ (safe_admissible fit))

private theorem exp_bound (P : State) (hb : ∀ X, |F X| ≤ M) :
    |expectation P F| ≤ M := by
  simpa only [expectation, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P.toMeasure) (f := F) (C := M)
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hb X)

private theorem pinned_eq (p : Parameters) (n : ℕ) (B : Finset Site)
    (hf : Measurable F) (η : Pins B) :
    expectation (pinnedField p n B η) F =
      ∫ x, F (boxField n B x) ∂(pinned p n B η).toMeasure := by
  rw [expectation, pinnedField, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField n B).aemeasurable hf.aestronglyMeasurable]

theorem pinned_measurable (p : Parameters) (n : ℕ) (B : Finset Site) (hf : Measurable F) :
    Measurable (fun η : Pins B => expectation (pinnedField p n B η) F) := by
  simp_rw [pinned_eq p n B hf]
  exact MixIntegral.mean_measurable p n B (hf.comp (measurable_boxField n B))

/-- Averaging for the specified probability measure on pins. Shift by M to
apply the nonnegative integral identity for bind to a signed observable. -/
theorem average (p : Parameters) (n : ℕ) (B : Finset Site) (ν : ProbabilityMeasure (Pins B))
    (hf : Measurable F) (hb : ∀ X, |F X| ≤ M) :
    expectation (Mixture.state p n B ν) F =
      ∫ η, expectation (pinnedField p n B η) F ∂ν.toMeasure := by
  let G := F ∘ boxField n B
  let μ := Mixture.spinLaw p n B ν
  let κ := fun η : Pins B => (pinned p n B η).toMeasure
  let v := fun η : Pins B => ∫ x, G x ∂κ η
  have hμ : μ.toMeasure = ν.toMeasure.bind κ := rfl
  have hg : Measurable G := hf.comp (measurable_boxField n B)
  have hv : Measurable v := MixIntegral.mean_measurable p n B hg
  have hvg (η : Pins B) : expectation (pinnedField p n B η) F = v η :=
    pinned_eq p n B hf η
  have bound (x) : |G x| ≤ M := hb _
  have bnd (η) : |v η| ≤ M := (hvg η) ▸ exp_bound (pinnedField p n B η) hb
  have hi (ρ : ProbabilityMeasure (↥B → ℝ)) : Integrable G ρ.toMeasure :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bound x)
  have hj : Integrable v ν.toMeasure := Integrable.of_bound hv.aestronglyMeasurable M
    (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact bnd η)
  have hn (x) : 0 ≤ G x + M := by linarith only [(abs_le.mp (bound x)).1]
  have hp (η) : 0 ≤ v η + M := by linarith only [(abs_le.mp (bnd η)).1]
  have eq : (∫ x, G x + M ∂μ.toMeasure) = ∫ η, v η + M ∂ν.toMeasure := by
    have hm : Measurable (fun x => G x + M) := hg.add measurable_const
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) (hv.add measurable_const).aestronglyMeasurable,
      hμ, Measure.lintegral_bind (MixIntegral.pinned_measurable p n B).aemeasurable
        hm.ennreal_ofReal.aemeasurable]
    apply congrArg ENNReal.toReal
    refine lintegral_congr fun η => ?_
    have ht := ofReal_integral_eq_lintegral_ofReal
      ((hi (pinned p n B η)).add (integrable_const M)) (ae_of_all _ hn)
    simp only [Pi.add_apply, integral_add (hi (pinned p n B η)) (integrable_const M),
      integral_const, probReal_univ, one_smul] at ht
    exact ht.symm
  rw [integral_add (hi μ) (integrable_const M), integral_add hj (integrable_const M),
    integral_const, integral_const, probReal_univ, probReal_univ] at eq
  simp_rw [hvg]
  rw [expectation, Mixture.state, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable hf.aestronglyMeasurable]
  exact add_right_cancel eq

/-- Exact interior resampling before repairing the rare bad exteriors. -/
theorem resample (p : Parameters) (hR : 0 < R) (fit : TorusChart.Fits n s (cube n R))
    (hf : Measurable F) (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (hb : ∀ X, |F X| ≤ M) :
    expectation (torusState p n s) F =
      ∫ φ, expectation (pinnedField p n (cube n R) (rawPins fit φ)) F
        ∂(periodic p n s).toMeasure := by
  let d := TorusChart.chart fit p
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h := Laplace.constant n s p.field
  let r := quad p n (Torus n s)
  let l := quartic p n (Torus n s)
  have hμ : (periodic p n s).toMeasure = LatticeGibbs.Quartic.gibbsMeasure J h r l :=
    Laplace.periodic_eq p n s p.field
  have eq := Split.resample d.A J h r l (Cut.bonds_symm n) (qpos p n)
    (hf.comp (measurable_torusField n s)) (M := M) (fun _ => hb _)
  rw [← hμ] at eq
  rw [expectation, torusState, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField n s).aemeasurable hf.aestronglyMeasurable]
  exact eq.trans (integral_congr_ae (ae_of_all _ fun φ =>
    PinInterval.pin_value p hR fit hf hloc (Split.right d.A φ)))

private theorem error_on_bad {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hs : MeasurableSet S) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hb : ∀ x, |f x| ≤ M)
    (hc : ∀ x, |g x| ≤ M) (he : ∀ x ∈ S, f x = g x) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ 2*M*μ.real Sᶜ := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hj : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hc x)
  have hk : Integrable (Sᶜ.indicator fun _ => 2*M) μ := (integrable_const _).indicator hs.compl
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hk (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    by_cases hx : x ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), he x hx, sub_self, abs_zero]
    rw [indicator_of_mem (mem_compl hx), two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb x) (hc x))
  · rw [integral_indicator hs.compl, setIntegral_const, smul_eq_mul, mul_comm]

/-- A single admissible mixture for every bounded observable of the ball. -/
theorem estimate (p : Parameters) (hR : 0 < R) (fit : TorusChart.Fits n s (cube n R))
    (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (hb : ∀ X, |F X| ≤ M) :
    |expectation (torusState p n s) F - expectation (approximation p fit) F| ≤
      2*M*(periodic p n s).toMeasure.real (TorusChart.event fit)ᶜ := by
  have hf : Measurable F := hloc.mono (regionSigma_le _) le_rfl
  have hm := pinned_measurable p n (cube n R) hf
  rw [resample p hR fit hf hloc hb, approximation, average p n (cube n R) _ hf hb,
    pinLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_safePins fit).aemeasurable hm.aestronglyMeasurable]
  refine error_on_bad (TorusChart.event_meas fit)
    (hm.comp (measurable_rawPins fit)) (hm.comp (measurable_safePins fit))
    (fun _ => exp_bound _ hb) (fun _ => exp_bound _ hb) ?_
  intro φ hφ
  simp [safePins, hφ]

/-- The probability bound only counts the shell of the fixed cube.
The mesh threshold is independent of the size of the enclosing torus. -/
theorem uniform (p : Parameters) (spin : Inputs.SpinInequalities)
    (hR : 0 < R) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, 8*R ≤ side s →
      ∃ Q, Mixture p n (cube n R) Q ∧ ∀ F : Field → ℝ,
        Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F →
        (∀ X, |F X| ≤ M) → |expectation (torusState p n s) F - expectation Q F| < ε := by
  obtain ⟨a, ha, he⟩ := Cut.periodic_cost p Free.green_bounds spin.finite
  have ht := (cut_error_vanishes (R+1) ha).const_mul (2*M)
  rw [mul_zero] at ht
  filter_upwards [he, ht.eventually (gt_mem_nhds hε)] with n hn hsmall
  intro s hs
  let fit := PinInterval.fits n hR hs
  refine ⟨approximation p fit, mixture p fit, ?_⟩
  intro F hloc hb
  refine (estimate p hR fit hloc hb).trans_lt (lt_of_le_of_lt ?_ hsmall)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*M)
  rw [TorusChart.event_eq]
  exact (((hn s).2 (TorusChart.shell n s (cube n R))).2.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (PinInterval.shell_card n s R)) (by norm_num)) (Real.exp_pos _).le)

/-- Finite tests with a common mesh threshold, including the empty family. -/
theorem finite (p : Parameters) (spin : Inputs.SpinInequalities) (hR : 0 < R)
    (m : ℕ) (F : Fin m → Field → ℝ) (hF : ∀ i, IncreasingCylinder (F i))
    (hloc : ∀ i, Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] (F i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, 8*R ≤ side s →
      ∃ Q, Mixture p n (cube n R) Q ∧ ∀ i,
        |expectation (torusState p n s) (F i) - expectation Q (F i)| < ε := by
  choose C _ hC using fun i => (hF i).bound
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  filter_upwards [uniform p spin hR (le_max_left 0 B) hε] with n hn
  intro s hs
  obtain ⟨Q, hQ, he⟩ := hn s hs
  exact ⟨Q, hQ, fun i => he _ (hloc i) fun X =>
    (hC i X).trans ((hB (mem_range_self i)).trans (le_max_right _ _))⟩

end QuarticField.GrowingApprox
end
