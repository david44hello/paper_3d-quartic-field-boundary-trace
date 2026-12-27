-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GrowingApprox
public import QuarticField.CompareLaws
public import QuarticField.CutExpectation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField

namespace BoxSampling

/-- A cut is taken separately for each pin configuration, before mixing.
The Boolean is true for a cut box and false for an uncut one. -/
def law (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    ProbabilityMeasure (↥B → ℝ) :=
  if cut then cutPinned p n B η else pinned p n B η

/-- In the uncut case this unfolds to `Mixture`. -/
def Mixed (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site) (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure (Pins B), (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
    ∀ A : Set Field, MeasurableSet A →
      P.toMeasure A = ∫⁻ η, (law cut p n B η).toMeasure (boxField n B ⁻¹' A) ∂ν.toMeasure

variable {cut : Bool} {p : Parameters} {n : ℕ} {B D : Finset Site} {P : State}

theorem mixed_uncut : Mixed false p n B P ↔ Mixture p n B P := Iff.rfl

theorem deterministic (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (η : Pins B) (hη : admissible n η) :
    Mixed cut p n B ((law cut p n B η).map (boxField n B)) := by
  refine ⟨⟨Measure.dirac η, inferInstance⟩, ?_, ?_⟩
  · change ∀ᵐ z ∂Measure.dirac η, admissible n z
    rwa [ae_dirac_eq]
  · intro A hA
    change ((law cut p n B η).toMeasure.map (boxField n B)) A =
      ∫⁻ z, (law cut p n B z).toMeasure (boxField n B ⁻¹' A) ∂Measure.dirac η
    rw [Measure.map_apply (measurable_boxField n B) hA, lintegral_dirac]

theorem mean_measurable (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    {G : (↥B → ℝ) → ℝ} (hg : Measurable G) :
    Measurable (fun η : Pins B => ∫ φ, G φ ∂(law cut p n B η).toMeasure) := by
  cases cut
  · exact MixIntegral.mean_measurable p n B hg
  let E := cutEvent n B
  have he : MeasurableSet E := cut_measurable n B
  have eq (η : Pins B) : (∫ φ, G φ ∂(law true p n B η).toMeasure) =
      (∫ φ, E.indicator G φ ∂(pinned p n B η).toMeasure) /
      (∫ φ, E.indicator 1 φ ∂(pinned p n B η).toMeasure) := by
    rw [integral_indicator_one he, integral_indicator he, div_eq_mul_inv, mul_comm]
    change (∫ φ, G φ ∂((pinned p n B η).toMeasure E)⁻¹ •
      (pinned p n B η).toMeasure.restrict E) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  rw [funext eq]
  exact (MixIntegral.mean_measurable p n B (hg.indicator he)).div
    (MixIntegral.mean_measurable p n B (measurable_one.indicator he))

theorem law_measurable (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site) :
    Measurable (fun η : Pins B => (law cut p n B η).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have eq (η : Pins B) : (law cut p n B η).toMeasure A =
      ENNReal.ofReal (∫ φ, A.indicator 1 φ ∂(law cut p n B η).toMeasure) := by
    rw [integral_indicator_one hA, ofReal_measureReal]
  rw [funext eq]
  exact (mean_measurable cut p n B (measurable_one.indicator hA)).ennreal_ofReal

def spinLaw (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (ν : ProbabilityMeasure (Pins B)) : ProbabilityMeasure (↥B → ℝ) :=
  ⟨ν.toMeasure.bind (fun η => (law cut p n B η).toMeasure), by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (law_measurable cut p n B).aemeasurable]
    simp⟩

def state (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (ν : ProbabilityMeasure (Pins B)) : State :=
  (spinLaw cut p n B ν).map (boxField n B)

theorem state_apply (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (ν : ProbabilityMeasure (Pins B)) (A : Set Field) (hA : MeasurableSet A) :
    (state cut p n B ν).toMeasure A =
      ∫⁻ η, (law cut p n B η).toMeasure (boxField n B ⁻¹' A) ∂ν.toMeasure := by
  rw [state, ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_boxField n B) hA]
  exact Measure.bind_apply (measurable_boxField n B hA) (law_measurable cut p n B).aemeasurable

theorem mixed_state (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (ν : ProbabilityMeasure (Pins B)) (ha : ∀ᵐ η ∂ν.toMeasure, admissible n η) :
    Mixed cut p n B (state cut p n B ν) :=
  ⟨ν, ha, state_apply cut p n B ν⟩

theorem Mixed.realize (h : Mixed cut p n B P) :
    ∃ ν : ProbabilityMeasure (Pins B), (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      P = state cut p n B ν := by
  obtain ⟨ν, ha, hm⟩ := h
  refine ⟨ν, ha, ProbabilityMeasure.toMeasure_injective ?_⟩
  ext A hA
  exact (hm A hA).trans (state_apply cut p n B ν A hA).symm

theorem Mixed.fieldLaw (h : Mixed cut p n B P) : FieldLaw P := by
  obtain ⟨ν, _, rfl⟩ := h.realize
  exact Evaluation.box_law n B (spinLaw cut p n B ν)

theorem bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem bounded_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- Averaging inside the box for a bounded signed test. -/
theorem average (cut : Bool) (p : Parameters) (n : ℕ) (B : Finset Site)
    (ν : ProbabilityMeasure (Pins B)) {G : (↥B → ℝ) → ℝ} (hg : Measurable G)
    {M : ℝ} (hb : ∀ x, |G x| ≤ M) :
    (∫ x, G x ∂(spinLaw cut p n B ν).toMeasure) =
      ∫ η, ∫ x, G x ∂(law cut p n B η).toMeasure ∂ν.toMeasure := by
  let μ := (spinLaw cut p n B ν).toMeasure
  let κ := fun η => (law cut p n B η).toMeasure
  let v := fun η => ∫ x, G x ∂κ η
  have hμ : μ = ν.toMeasure.bind κ := rfl
  have hv : Measurable v := mean_measurable cut p n B hg
  have bv (η) : |v η| ≤ M := bound (κ η) hb
  have hi := bounded_int μ hg hb
  have hj := bounded_int ν.toMeasure hv bv
  have hn (x) : 0 ≤ G x + M := by linarith only [(abs_le.mp (hb x)).1]
  have hp (η) : 0 ≤ v η + M := by linarith only [(abs_le.mp (bv η)).1]
  have eq : (∫ x, G x + M ∂μ) = ∫ η, v η + M ∂ν.toMeasure := by
    have hm : Measurable (fun x => G x + M) := hg.add measurable_const
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) (hv.add measurable_const).aestronglyMeasurable,
      hμ, Measure.lintegral_bind (law_measurable cut p n B).aemeasurable
        hm.ennreal_ofReal.aemeasurable]
    apply congrArg ENNReal.toReal
    refine lintegral_congr fun η => ?_
    have ht := ofReal_integral_eq_lintegral_ofReal
      ((bounded_int (κ η) hg hb).add (integrable_const M)) (ae_of_all _ hn)
    simp only [Pi.add_apply, integral_add (bounded_int (κ η) hg hb) (integrable_const M),
      integral_const, probReal_univ, one_smul] at ht
    exact ht.symm
  rw [integral_add hi (integrable_const M), integral_add hj (integrable_const M),
    integral_const, integral_const, probReal_univ, probReal_univ] at eq
  exact add_right_cancel eq

variable (room : Shifted.Room B D 0)

def restrictSpins (room : Shifted.Room B D 0) (φ : ↥D → ℝ) (i : ↥B) : ℝ :=
  φ (Shifted.sites room i).val

theorem restrict_measurable : Measurable (restrictSpins room) :=
  Measurable.of_eval fun i => measurable_pi_apply (Shifted.sites room i).val

def rawPins (room : Shifted.Room B D 0) (φ : ↥D → ℝ) : Pins B :=
  fun j => φ (Shifted.layer room j).val

theorem raw_measurable : Measurable (rawPins room) :=
  Measurable.of_eval fun j => measurable_pi_apply (Shifted.layer room j).val

/-- Interior conditioning on the actual exterior neighbours for each pin
configuration of the large box. -/
theorem replace_pinned (cut : Bool) (p : Parameters) (n : ℕ) (η : Pins D)
    {G : (↥B → ℝ) → ℝ} (hg : Measurable G) {M : ℝ} (hb : ∀ x, |G x| ≤ M) :
    (∫ φ, G (restrictSpins room φ) ∂(law cut p n D η).toMeasure) =
      ∫ φ, ∫ x, G x ∂(law cut p n B (rawPins room φ)).toMeasure
        ∂(law cut p n D η).toMeasure := by
  let a := Shifted.chart room p n η
  have sym (i j : ↥D) : Cut.freeBonds n D i j = Cut.freeBonds n D j i :=
    Cut.bonds_symm n i.val j.val
  cases cut
  · have eq := Split.resample a.A (Cut.freeBonds n D) (PinOrder.source p n D η)
      (Buffered.quad p n ↥D) (Buffered.quartic p n ↥D) sym (Buffered.qpos p n)
      (hg.comp a.measurable) (M := M) (fun _ => hb _)
    exact eq.trans (integral_congr_ae (ae_of_all _ fun φ =>
      PinInterval.kernel_read a G (Split.right a.A φ)))
  · have eq := (a.replace sym hg hb).1
    rw [Shifted.pin_eq] at eq
    exact eq

/-- The same exterior resampling identity holds for every pin mixture. -/
theorem replace (cut : Bool) (p : Parameters) (n : ℕ) (ν : ProbabilityMeasure (Pins D))
    {G : (↥B → ℝ) → ℝ} (hg : Measurable G) {M : ℝ} (hb : ∀ x, |G x| ≤ M) :
    (∫ φ, G (restrictSpins room φ) ∂(spinLaw cut p n D ν).toMeasure) =
      ∫ φ, ∫ x, G x ∂(law cut p n B (rawPins room φ)).toMeasure
        ∂(spinLaw cut p n D ν).toMeasure := by
  have hm := (mean_measurable cut p n B hg).comp (raw_measurable room)
  refine (average cut p n D ν (hg.comp (restrict_measurable room)) (M := M) (fun _ => hb _)).trans
    (Eq.trans ?_ (average cut p n D ν hm (M := M) (fun _ => bound _ hb)).symm)
  exact integral_congr_ae (ae_of_all _ fun η => replace_pinned room cut p n η hg hb)

end BoxSampling

/-- Arbitrary admissible mixtures, including deterministic pins, in cut boxes. -/
abbrev CutMixture := BoxSampling.Mixed true

def CutBoxLimit (p : Parameters) (P : State) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ℕ → Finset Site) (Q : ℕ → State),
    Exhausts n B ∧ (∀ j, CutMixture p (n j) (B j) (Q j)) ∧ LocalWeak Q P

theorem CutBox.mixture {p : Parameters} {n R : ℕ} {plus : Bool} {P : State}
    (h : CutBox p n R plus P) : CutMixture p n (cube n R) P := by
  rw [h.eq_cutField]
  exact BoxSampling.deterministic true p n _ _ (fixed_admissible n R plus)

end QuarticField
end
