-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GibbsKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Split
open LatticeGibbs.Quartic

variable {I : Type} [Fintype I]
variable (A : I → Prop) [DecidablePred A] (J : I → I → ℝ) (h r l : I → ℝ)

/-- Estimate a nonnegative, possibly unbounded observable on the event
of good exterior data. Integrability of the weighted polynomial is enough. -/
theorem on_good (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {S : Set (Out A → ℝ)} (hs : MeasurableSet S)
    {F : (I → ℝ) → ℝ} (hf : ∀ φ, 0 ≤ F φ)
    (hi : Integrable (fun φ => weight J h r l φ * F φ)) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ y ∈ S, kernel A J h r l F y ≤ B) :
    (∫ φ in right A ⁻¹' S, F φ ∂gibbsMeasure J h r l) ≤ B := by
  let E := right A ⁻¹' S
  have he : MeasurableSet E := right_measurable A hs
  have h1 : Integrable (fun φ => weight J h r l φ * E.indicator F φ) := by
    convert hi.indicator he using 1
    funext φ
    by_cases h : φ ∈ E <;> simp [h]
  have hk (y) : kernel A J h r l (E.indicator F) y ≤ B := by
    by_cases hy : y ∈ S
    · simpa only [kernel, E, Set.indicator, Set.mem_preimage, (projections A _ y).2, hy,
        ite_true] using hc y hy
    · simpa [kernel, E, Set.indicator, (projections A _ y).2, hy] using hb
  have ht := total_mass A J h r l sym hl
  rw [← integral_indicator he, integration A J h r l sym hl _ h1]
  have hm : Integrable (marginal A J h r l) := integrable_of_integral_eq_one ht
  calc
    _ ≤ ∫ y, marginal A J h r l y * B := by
      refine integral_mono_of_nonneg ?_ (hm.mul_const B) ?_
      · exact ae_of_all _ fun y => mul_nonneg (marginal_pos A J h r l hl y).le
          (integral_nonneg (fun x => Set.indicator_nonneg (fun φ _ => hf φ) _))
      · exact ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hk y) (marginal_pos A J h r l hl y).le
    _ = B := by rw [integral_mul_const, ht, one_mul]

end Split

namespace Critical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exceptional {Y : Ω → ℝ} (h2 : Integrable (fun x => Y x ^ 2) μ)
    (h4 : Integrable (fun x => Y x ^ 4) μ) {a : ℝ} (ha : 0 < a)
    {A B E : ℝ} (hb : (∫ x, Y x ^ 4 ∂μ) ≤ B / a^3)
    (S : Set Ω) (hs : MeasurableSet S) (he : μ.real Sᶜ ≤ E)
    (hg : (∫ x in S, Y x ^ 2 ∂μ) ≤ A) :
    (∫ x, Y x ^ 2 ∂μ) ≤ A + (B*a + (a^4)⁻¹ * E) := by
  rw [← integral_add_compl hs h2]
  refine add_le_add hg ?_
  calc
    _ ≤ ∫ x in Sᶜ, a^4 * Y x ^ 4 + (a^4)⁻¹ ∂μ := by
      refine integral_mono h2.integrableOn
        (((h4.const_mul (a^4)).add (integrable_const (a^4)⁻¹)).integrableOn) fun x => ?_
      change Y x^2 ≤ a^4 * Y x ^ 4 + (a^4)⁻¹
      apply le_of_mul_le_mul_left _ (pow_pos ha 4)
      rw [mul_add, mul_inv_cancel₀ (pow_pos ha 4).ne']
      linarith only [sq_nonneg (a^4 * Y x^2 - 1/2)]
    _ ≤ _ := by
      rw [integral_add (h4.integrableOn.const_mul _) (integrable_const _),
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real Sᶜ)]
      have h0 := setIntegral_le_integral h4 (ae_of_all _ fun x => by positivity) (s := Sᶜ)
      refine add_le_add ((mul_le_mul_of_nonneg_left (h0.trans hb) (by positivity : 0 ≤ a^4)).trans_eq
        (by field_simp)) (mul_le_mul_of_nonneg_left he (by positivity))

end Critical

end QuarticField
end
