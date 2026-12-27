-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CrossRatio

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Real

variable {I X Y : Type}

/-- Change one piece at a time. The partition can have empty pieces,
and the spins can take any values in X, including interval endpoints. -/
theorem partition {m : ℕ} (part : I → Fin m) {p : (I → X) → Y → ℝ}
    (hp : ∀ x y, 0 < p x y) {B : ℝ}
    (step : ∀ i : Fin m, ∀ x x' : I → X, (∀ j, part j ≠ i → x j = x' j) →
      ∀ y y', p x y * p x' y' ≤ exp B * (p x y' * p x' y)) :
    Cross p (exp (m * B)) := by
  intro x x' y y'
  let z (k : ℕ) (j : I) := if (part j).val < k then x' j else x j
  have h0 : z 0 = x := by ext; simp [z]
  have hm : z m = x' := by ext j; simp [z, (part j).isLt]
  have h (k) (hk : k < m) : ∀ y y', p (z k) y * p (z (k+1)) y' ≤
      exp B * (p (z k) y' * p (z (k+1)) y) := by
    apply step ⟨k,hk⟩
    intro j hj
    have hne : (part j).val ≠ k := fun e => hj (Fin.ext e)
    have iff : (part j).val < k+1 ↔ (part j).val < k := by omega
    simp only [z, iff]
  have ht := path hp m h y y'
  rwa [h0, hm, ← exp_natCast_mul] at ht

theorem covered {m d q : ℕ} (part : I → Fin m) {p : (I → X) → Y → ℝ}
    (hp : ∀ x y, 0 < p x y) {B : ℝ} (hb : 0 ≤ B) (hm : m ≤ d*q)
    (step : ∀ i : Fin m, ∀ x x' : I → X, (∀ j, part j ≠ i → x j = x' j) →
      ∀ y y', p x y * p x' y' ≤ exp B * (p x y' * p x' y)) :
    Cross p (exp ((d*B) * q)) := by
  intro x x' y y'
  refine (partition part hp step x x' y y').trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_pos (hp _ _) (hp _ _)).le
  apply exp_le_exp.mpr
  have hc : (m:ℝ) ≤ (d:ℝ)*q := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right hc hb]

variable [MeasurableSpace X] {p : X → Y → ℝ} {C : ℝ}

def conditional (μ : Measure X) (p : X → Y → ℝ) (F : X → ℝ) (y : Y) :=
  ∫ x, p x y / (∫ u, p u y ∂μ) * F x ∂μ

theorem Cross.expectation (h : Cross p C) (μ : Measure X)
    (hi : ∀ y, Integrable (fun x => p x y) μ) (hz : ∀ y, 0 < ∫ x, p x y ∂μ)
    {F : X → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (y z : Y) :
    conditional μ p F y ≤ C * conditional μ p F z := by
  have hu (w : Y) :
      Integrable (fun x => p x w / (∫ u, p u w ∂μ) * F x) μ := by
    have hn : ∀ᵐ x ∂μ, ‖F x‖ ≤ 1 := ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
      exact (hb x).2
    simpa only [mul_comm] using ((hi w).div_const (∫ u, p u w ∂μ)).bdd_mul
      hf.aestronglyMeasurable hn
  rw [conditional, conditional, ← integral_const_mul]
  refine integral_mono (hu y) ((hu z).const_mul _) fun x => ?_
  exact (mul_le_mul_of_nonneg_right (h.normalize μ hi hz x y z) (hb x).1).trans_eq (mul_assoc _ _ _)

/-- Compare any two mixtures, allowing different spaces and measurable
choices of exterior spins. -/
theorem Cross.mixtures {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (h : Cross p C) (μ : Measure X)
    (hi : ∀ y, Integrable (fun x => p x y) μ) (hz : ∀ y, 0 < ∫ x, p x y ∂μ)
    {F : X → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (ν : Measure U) (τ : Measure V) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (u : U → Y) (v : V → Y)
    (hu : Integrable (conditional μ p F ∘ u) ν)
    (hv : Integrable (conditional μ p F ∘ v) τ) :
    (∫ x, conditional μ p F (u x) ∂ν) ≤ C * (∫ x, conditional μ p F (v x) ∂τ) := by
  have he (x : U) : conditional μ p F (u x) ≤ C * ∫ y, conditional μ p F (v y) ∂τ := by
    have ht := integral_mono (integrable_const (conditional μ p F (u x))) (hv.const_mul C)
      (fun y => h.expectation μ hi hz hf hb (u x) (v y))
    simpa [Function.comp_def, integral_const_mul] using ht
  simpa only [Function.comp_apply, integral_const, probReal_univ, one_smul] using
    integral_mono hu (integrable_const _) he

end Comparison

end QuarticField
end
