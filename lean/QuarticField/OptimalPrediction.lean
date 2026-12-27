-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Posterior

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace QuarticField.OptimalPrediction
open Denoise Posterior

/-- Orthogonality against the difference of the two predictions suffices
for the exact decomposition of the squared loss. -/
private theorem risk_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (orth : (∫ x, f x * (g x - h x) ∂μ) = ∫ x, g x * (g x - h x) ∂μ) :
    (∫ x, (f x - h x) ^ 2 ∂μ) =
      (∫ x, (f x - g x) ^ 2 ∂μ) + ∫ x, (g x - h x) ^ 2 ∂μ := by
  have cross : (∫ x, (f x - g x) * (g x - h x) ∂μ) = 0 := by
    simp_rw [sub_mul]
    exact (integral_sub (hf.integrable_mul (hg.sub hh))
      (hg.integrable_mul (hg.sub hh))).trans (sub_eq_zero.mpr orth)
  have i₁ : Integrable (fun x => (f x - g x) ^ 2) μ := (hf.sub hg).integrable_sq
  have i₂ : Integrable (fun x => (g x - h x) ^ 2) μ := (hg.sub hh).integrable_sq
  have i₁₂ : Integrable (fun x => (f x - g x) ^ 2 + (g x - h x) ^ 2) μ := i₁.add i₂
  have i₃ : Integrable (fun x => (f x - g x) * (g x - h x)) μ :=
    (hf.sub hg).integrable_mul (hg.sub hh)
  calc
    _ = ∫ x, ((f x - g x) ^ 2 + (g x - h x) ^ 2) +
        2 * ((f x - g x) * (g x - h x)) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      ring
    _ = _ := by
      rw [integral_add i₁₂ (i₃.const_mul 2), integral_add i₁ i₂,
        integral_const_mul, cross, mul_zero, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
  {Z : Ω → Vec d} {F f : Ω → ℝ} {B M : ℝ} {h : Vec d → ℝ}

private theorem observable_memLp (P : ProbabilityMeasure Ω) (w : Weight d)
    (hZ : Measurable Z) (mh : Measurable h) (bh : ∀ y, |h y| ≤ M) :
    MemLp (fun a => h (observation w Z a)) 2 (P.toMeasure.prod (standard d)) :=
  MemLp.of_bound (mh.comp (observation_meas w hZ)).aestronglyMeasurable M
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact bh _)

/-- Exact Pythagorean identity on the product space. The law used to
construct the posterior is that of (F,Z), even when the target is f. -/
theorem pythagorean (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    (hf : MemLp f 2 P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    (mh : Measurable h) (bh : ∀ y, |h y| ≤ M) :
    (∫ a, (f a.1 - h (observation w Z a)) ^ 2 ∂P.toMeasure.prod (standard d)) =
      (∫ a, (f a.1 - posterior B (parameters P F Z w) (observation w Z a)) ^ 2
        ∂P.toMeasure.prod (standard d)) +
      ∫ a, (posterior B (parameters P F Z w) (observation w Z a) - h (observation w Z a)) ^ 2
        ∂P.toMeasure.prod (standard d) := by
  obtain ⟨x, hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  let R := posterior B (parameters P F Z w)
  have mR : Measurable R := posterior_meas hB _
  have bR (y) : |R y| ≤ B := posterior_le hB _ y
  refine risk_split (hf.comp_fst (standard d)) (observable_memLp P w hZ mR bR)
    (observable_memLp P w hZ mh bh) ?_
  exact tested_of_agrees w hZ mF bF (hf.integrable (by norm_num)) ha
    (h := fun y => R y - h y) (mR.sub mh)
    (M := B + M) (fun y => (abs_sub _ _).trans (add_le_add (bR y) (bh y)))

/-- The integrated posterior loss is integrable and bounded by the
competitor's risk. This also gives the two inputs used by `risk_limsup`. -/
theorem noisy_risk (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    (hf : MemLp f 2 P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    (mh : Measurable h) (bh : ∀ y, |h y| ≤ M) :
    Integrable (fun x => ∫ u, (f x - posterior B (parameters P F Z w)
      (noisy w (Z x) u)) ^ 2 ∂standard d) P.toMeasure ∧
    (∫ x, ∫ u, (f x - posterior B (parameters P F Z w) (noisy w (Z x) u)) ^ 2
      ∂standard d ∂P.toMeasure) ≤
    ∫ a, (f a.1 - h (noisy w (Z a.1) a.2)) ^ 2 ∂P.toMeasure.prod (standard d) := by
  obtain ⟨x, hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  let p := parameters P F Z w
  have iR := observable_memLp P w hZ (posterior_meas hB p) (posterior_le hB p)
  have hi : Integrable (fun a => (f a.1 - posterior B p (observation w Z a)) ^ 2)
      (P.toMeasure.prod (standard d)) := ((hf.comp_fst (standard d)).sub iR).integrable_sq
  refine ⟨hi.integral_prod_left, (integral_prod _ hi).symm.le.trans ?_⟩
  refine le_trans ?_ (pythagorean w hZ mF bF hf ha mh bh).symm.le
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Removing the independent noise by Jensen can only decrease the loss.
The target may be any square-integrable version agreeing with F on Z. -/
theorem denoised_le (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    (hf : MemLp f 2 P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    (mh : Measurable h) (bh : ∀ y, |h y| ≤ M) :
    (∫ x, (f x - predictor B (parameters P F Z w) (Z x)) ^ 2 ∂P.toMeasure) ≤
      ∫ a, (f a.1 - h (noisy w (Z a.1) a.2)) ^ 2 ∂P.toMeasure.prod (standard d) := by
  obtain ⟨x, hx⟩ := bF.exists
  obtain ⟨hi, he⟩ := noisy_risk w hZ mF bF hf ha mh bh
  exact (denoise ((abs_nonneg _).trans hx) (parameters P F Z w) Z f hi).trans he

/-- Prediction for unit-bounded observables. The measurable
competitor may have any finite uniform bound. -/
theorem optimal_prediction (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ 1)
    (mf : Measurable f) (bf : ∀ᵐ x ∂P.toMeasure, |f x| ≤ 1)
    (ha : Agrees P.toMeasure Z f F) (mh : Measurable h) (bh : ∀ y, |h y| ≤ M) :
    (∫ x, (f x - predictor 1 (parameters P F Z w) (Z x)) ^ 2 ∂P.toMeasure) ≤
      ∫ a, (f a.1 - h (noisy w (Z a.1) a.2)) ^ 2 ∂P.toMeasure.prod (standard d) := by
  have hf : MemLp f 2 P.toMeasure :=
    MemLp.of_bound mf.aestronglyMeasurable 1
      (bf.mono fun _ hx => by rw [Real.norm_eq_abs]; exact hx)
  exact denoised_le w hZ mF bF hf ha mh bh

end QuarticField.OptimalPrediction
end
