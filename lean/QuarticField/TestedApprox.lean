-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SoftOrder
public import QuarticField.OrderOfLimits
public import QuarticField.Prediction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace SoftOrder
open ExteriorTests

def signed (b : Bool) (F : Field → ℝ) : Field → ℝ := if b then F else -F

theorem signed_expectation (b : Bool) (P : State) (F : Field → ℝ) :
    expectation P (signed b F) = Mesh.value b P F := by
  cases b <;> simp [expectation, Mesh.value, signed, integral_neg]

theorem signed_test {F H : Field → ℝ} {U : Set Space} (b : Bool)
    (hf : IncreasingCylinder F) (hh : Test01 U H) :
    ContinuousObservable (fun X => signed b F X * H X) := by
  have hm : Measurable (signed b F) := by
    cases b
    · exact (PinOrder.meas hf).neg
    · exact PinOrder.meas hf
  obtain ⟨M, hM, hbound⟩ := hf.bound
  refine ⟨hm.mul hh.basic.1, ⟨M, fun X => ?_⟩, ?_⟩
  · have hu : |signed b F X| ≤ M := by cases b <;> simpa [signed] using hbound X
    rw [abs_mul, abs_of_nonneg (hh.basic.2 X).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh.basic.2 X).2).trans hu
  intro X Y hx hy hl
  have hz := hf.observable.2.2 X Y hx hy hl
  have hH := hh.limit hx hy hl
  cases b
  · exact hz.neg.mul hH
  · exact hz.mul hH

theorem one (U : Set Space) : Test01 U (fun _ => 1) := by
  simpa only [sub_zero] using (Test01.zero (W := U)).compl

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem tested_error {f g H : Ω → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hH : Measurable H) (hb : ∀ x, |H x| ≤ 1)
    (hi : Integrable (fun x => (f x - g x)^2) μ)
    (he : (∫ x, (f x - g x)^2 ∂μ) ≤ δ^2) :
    |(∫ x, f x * H x ∂μ) - (∫ x, g x * H x ∂μ)| ≤ δ := by
  have bound : ∀ᵐ x ∂μ, ‖H x‖ ≤ 1 := ae_of_all _ fun x => by simpa using hb x
  have h := Prediction.error (w := fun x => f x - g x) (ae_of_all _ hb) hi (δ⁻¹) (by positivity)
  have hz := mul_le_mul_of_nonneg_left he (sq_nonneg δ⁻¹)
  have h1 : δ⁻¹^2 * δ^2 = 1 := by field_simp
  have hf' : Integrable (fun x => f x * H x) μ := by
    simpa only [mul_comm] using hf.bdd_mul hH.aestronglyMeasurable bound
  have hg' : Integrable (fun x => g x * H x) μ := by
    simpa only [mul_comm] using hg.bdd_mul hH.aestronglyMeasurable bound
  have eq : (∫ x, (f x-g x) * H x ∂μ) = (∫ x, f x * H x ∂μ) - ∫ x, g x * H x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub hf' hg'
  rw [eq] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ⁻¹ by positivity)
  rw [mul_assoc 2 δ⁻¹ δ, inv_mul_cancel₀ hd.ne']
  linarith only [h, hz, h1]

/-- Transfer one approximating trace test, with a prescribed error.
The spaces and measures may vary with the index j. -/
theorem pass {Ωj : ℕ → Type} [∀ j, MeasurableSpace (Ωj j)]
    (μ : ∀ j, Measure (Ωj j)) [∀ j, IsProbabilityMeasure (μ j)]
    (f g H : ∀ j, Ωj j → ℝ) {δ L R : ℝ} (hd : 0 < δ)
    (hH : ∀ j, Measurable (H j)) (hb : ∀ j x, |H j x| ≤ 1)
    (approx : ∀ᶠ j in atTop, Integrable (f j) (μ j) ∧ Integrable (g j) (μ j) ∧
      Integrable (fun x => (f j x - g j x)^2) (μ j) ∧
        (∫ x, (f j x - g j x)^2 ∂μ j) ≤ δ^2)
    (lim : Tendsto (fun j => ∫ x, g j x * H j x ∂μ j) atTop (𝓝 R))
    (h : ∀ᶠ j in atTop, L ≤ (∫ x, f j x * H j x ∂μ j) + δ) :
    L ≤ R + 2*δ := by
  refine ge_of_tendsto (lim.add_const (2*δ)) ?_
  filter_upwards [approx,h] with j hj hj'
  have hh := (abs_le.mp (tested_error hd hj.1 hj.2.1 (hH j) (hb j) hj.2.2.1 hj.2.2.2)).2
  linarith only [hh,hj']

end SoftOrder

end QuarticField
end
