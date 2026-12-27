-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.RestrictedMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Split
open LatticeGibbs.Quartic
variable {I : Type} [Fintype I]

/-- The upper estimate for a signed observable. If the integral over
exterior variables vanishes by definition, its upper bound still holds. -/
theorem signed_on_good (A : I → Prop) [DecidablePred A] (J : I → I → ℝ) (h r l : I → ℝ)
    (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {S : Set (Out A → ℝ)} (hs : MeasurableSet S)
    {F : (I → ℝ) → ℝ} (hi : Integrable (fun φ => weight J h r l φ * F φ))
    {B : ℝ} (hb : 0 ≤ B) (hc : ∀ y ∈ S, kernel A J h r l F y ≤ B) :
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
  by_cases hn : Integrable (fun y => marginal A J h r l y * kernel A J h r l (E.indicator F) y)
  · exact (integral_mono hn (hm.mul_const B) fun y =>
      mul_le_mul_of_nonneg_left (hk y) (marginal_pos A J h r l hl y).le).trans_eq
        (by rw [integral_mul_const,ht,one_mul])
  · rw [integral_undef hn]; exact hb

end Split

namespace HalfCube
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The cut error needs only a variance bound. Center at the unknown
mean and absorb its coefficient on the exceptional event. -/
theorem absorb {Y : Ω → ℝ} (h1 : Integrable Y μ) (h2 : Integrable (fun x => Y x ^ 2) μ)
    {a C B : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hv : a^2 * ((∫ x, Y x ^ 2 ∂μ) - (∫ x, Y x ∂μ)^2) ≤ B)
    {S : Set Ω} (hs : MeasurableSet S) (hg : (∫ x in S, Y x ∂μ) ≤ C)
    (he : μ.real Sᶜ ≤ 1/2) (ht : μ.real Sᶜ ≤ a^2) :
    (∫ x, Y x ∂μ) ≤ 2*(C+B+1) := by
  let m := ∫ x, Y x ∂μ
  by_cases hn : m ≤ 0
  · exact hn.trans (by positivity)
  let f := fun x => Y x^2 - 2*m * Y x + m^2
  have hi : Integrable f μ := (h2.sub (h1.const_mul _)).add (integrable_const _)
  have hv' : a^2 * (∫ x, f x ∂μ) ≤ B := by
    unfold f
    rw [integral_add (h2.sub' (h1.const_mul (2*m))) (integrable_const _),
      integral_sub h2 (h1.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul]
    unfold m
    linarith only [hv]
  have hbad : (∫ x in Sᶜ, Y x ∂μ) ≤ B + (m/2 + 1) := by
    have hle (x) : Y x ≤ a^2 * f x + (m + (a^2)⁻¹) := by
      apply le_of_mul_le_mul_left _ (pow_pos ha 2)
      rw [mul_add,mul_add _ m,mul_inv_cancel₀ (pow_pos ha 2).ne']
      unfold f
      linarith only [sq_nonneg (a^2*(Y x-m)-1/2)]
    refine (integral_mono h1.integrableOn
      ((hi.const_mul (a^2)).add (integrable_const _)).integrableOn hle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi.integrableOn.const_mul _) (integrable_const _),
      integral_const_mul,setIntegral_const,smul_eq_mul,mul_add (μ.real Sᶜ)]
    refine add_le_add ((mul_le_mul_of_nonneg_left (setIntegral_le_integral hi ?_)
      (sq_nonneg a)).trans hv') (add_le_add ?_ ?_)
    · exact ae_of_all _ fun x => by change (0:ℝ) ≤ f x; unfold f; nlinarith only [sq_nonneg (Y x-m)]
    · exact (mul_le_mul_of_nonneg_right he (le_of_not_ge hn)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
        (mul_inv_cancel₀ (pow_pos ha 2).ne')
  have heq : (∫ x in S, Y x ∂μ) + ∫ x in Sᶜ, Y x ∂μ = m := integral_add_compl hs h1
  change m ≤ _
  linarith only [heq,hg,hbad]

end HalfCube

end QuarticField
end
