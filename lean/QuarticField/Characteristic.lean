-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MassBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open PeriodicMass Threshold

namespace Inputs

/-- Peroni–Weber (1.20) for a constant smooth test on sufficiently large dyadic
reference torus. The constant test has value t/L³. The condition on
the side is the sufficient condition in their Theorem 1.2 with the
uniform exponential envelope from (2.9), for a fixed auxiliary mass
above the threshold of (1.5). The mass in this paper is one lower. -/
def ConstantModes (p : Parameters) : Prop :=
  ∃ u A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ j in atTop, ∀ m ∈ Set.Ioo (u+1) (u+2),
    (∀ s ≥ refIndex j, A * Real.exp (-c * side s) ≤ (m-u)/2) →
    ∀ t : ℝ, ∃ z : ℝ, Tendsto (fun n => ∫ φ,
      Real.cos (t * PeriodicMass.average (refIndex j) n φ)
      ∂(torus p (refIndex j) n m).toMeasure) atTop (𝓝 z)

end Inputs

namespace ReferencePair
open Real
variable {p : Parameters}

theorem constant_interval (h : Inputs.ConstantModes p) :
    ∃ u v : ℝ, u < v ∧ ∀ᶠ j in atTop, ∀ m ∈ Set.Ioo u v, ∀ t : ℝ,
      ∃ z : ℝ, Tendsto (fun n => ∫ φ, cos (t * PeriodicMass.average (refIndex j) n φ)
        ∂(torus p (refIndex j) n m).toMeasure) atTop (𝓝 z) := by
  obtain ⟨u,A,c,hA,hc,ht⟩ := h
  have hg : Tendsto (fun j => A * exp (-c * side (refIndex j))) atTop (𝓝 0) := by
    have hz := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (ref_tendsto.const_mul_atTop hc))
    simpa only [neg_mul, Function.comp_def, Pi.neg_apply, mul_zero] using hz.const_mul A
  refine ⟨u+1,u+2,by linarith,?_⟩
  filter_upwards [ht,hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j ht' hj
  intro m hm
  apply ht' m hm
  intro s hs
  have hl : (side (refIndex j) : ℝ) ≤ side s := by
    exact_mod_cast (show side (refIndex j) ≤ side s by unfold side; omega)
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl
    (neg_nonpos.mpr hc.le))) hA).trans (hj.le.trans (by linarith only [hm.1]))

def diffTest (t : ℝ) (s n : ℕ) (φ : Torus n s → ℝ) :=
  1 - cos (2*t * PeriodicMass.average s n φ)

theorem diff_meas (t : ℝ) (s n : ℕ) : Measurable (diffTest t s n) := by
  unfold diffTest PeriodicMass.average
  fun_prop

theorem diff_range (t : ℝ) (s n : ℕ) (φ : Torus n s → ℝ) :
    diffTest t s n φ ∈ Set.Icc (0:ℝ) 2 := by
  unfold diffTest
  exact ⟨sub_nonneg.mpr (cos_le_one _), by linarith only [neg_one_le_cos (2*t * PeriodicMass.average s n φ)]⟩

theorem scalar_limit (h : Bound p) (hw : Inputs.ConstantModes p) :
    ∀ᶠ j in atTop, ∀ t m : ℝ, ∃ z, Tendsto (fun n =>
      ∫ φ, diffTest t (refIndex j) n φ ∂(torus p (refIndex j) n m).toMeasure) atTop (𝓝 z) := by
  obtain ⟨u,v,huv,hi⟩ := constant_interval hw
  filter_upwards [hi] with j hj
  intro t
  apply continue_bounded h _ _ (B := 2) (by norm_num) (diff_meas t _) (diff_range t _) huv
  intro m hm
  obtain ⟨z,hz⟩ := hj m hm (2*t)
  refine ⟨1-z,(tendsto_const_nhds.sub hz).congr' (Eventually.of_forall fun n => ?_)⟩
  let μ := (torus p (refIndex j) n m).toMeasure
  have hi : Integrable (fun φ => cos (2*t * PeriodicMass.average (refIndex j) n φ)) μ :=
    Integrable.of_bound (by unfold PeriodicMass.average; fun_prop) 1
      (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  dsimp only [diffTest]
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

theorem square_error (x : ℝ) :
    |x^2 - (1-cos (2*x))/2| ≤ x^4 := by
  rw [Real.cos_two_mul', show (1-(cos x^2-sin x^2))/2 = sin x^2 by linarith [sin_sq_add_cos_sq x], sq_sub_sq, abs_mul]
  have h1 : |x+sin x| ≤ 2*|x| := by
    linarith only [abs_add_le x (sin x),show |sin x| ≤ |x| from abs_sin_le_abs]
  have h2 := mul_le_mul h1 (abs_sub_sin_le x) (abs_nonneg _) (by positivity)
  refine h2.trans ?_
  have he : 2*|x| * (|x|^3/6) = |x|^4/3 := by ring
  rw [he, show |x|^4 = x^4 by rw [Even.pow_abs (by decide : Even 4)]]
  linarith only [show 0 ≤ x^4 by positivity]

end ReferencePair

end QuarticField
end
