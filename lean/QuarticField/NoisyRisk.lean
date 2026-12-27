-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FibreVariance
public import QuarticField.OptimalPrediction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Denoise PinGradient NoisyResponse SoftHessian Surface LatticeGibbs.Quartic

namespace FibreVariance
variable {I : Type} [Fintype I] {m : I → ℝ} {r q : ℕ} (σ : Fin r ≃ Fixed m)
  {J : I → I → ℝ} {h R : I → ℝ} {L k a d A C : ℝ} {b : Fin q → Fixed m → ℝ}
  {F : (I → ℝ) → ℝ}

/-- Combine the full observation risk and the fibre variance with their
exact coefficients. The identity uses the posterior conditional mean. -/
theorem competitor (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val) :
    let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
    let Y := Posterior.observation w (readPins σ)
    ∃ g : Vec q → ℝ, Measurable g ∧ (∀ z, |g z| ≤ 1) ∧
      (∫ x, (F x.1 - g (Posterior.project (weights σ) (rows σ b) (Y x)))^2 ∂μ) ≤
        2 * square m (fun _ => C) / k + square m (fun _ => 2*C) / (d*a*k/8) := by
  intro μ Y
  have := isProbabilityMeasure_gibbsMeasure J h R (fun _ => L) (fun _ => hl)
  obtain ⟨g,hg,bg,err⟩ :=
    variance σ bl spin hl sym nn hk hm ha hd hc hr large cover est hb w hw
  let H := g ∘ Posterior.project (weights σ) (rows σ b)
  have hH : Measurable H := hg.comp (Posterior.project_measurable _ _)
  have bH (y) : |H y| ≤ 1 := bg _
  let E := fun y => e J h R L m k (extendPins σ y) F
  have hE : Measurable E :=
    est.lip.continuous.measurable.comp (extendPins_continuous σ).measurable
  have bE (y) : |E y| ≤ 1 := e_bounded J h R L m k _ hl hb
  have hY : Measurable Y := Posterior.observation_meas w (readPins_continuous σ).measurable
  let U := fun y => (E y - H y)^2
  have hu : Measurable U := (hE.sub hH).pow_const _
  have hi : Integrable (fun x => U (Y x)) μ := by
    refine Integrable.of_bound (hu.comp hY).aestronglyMeasurable ((1+1)^2)
      (ae_of_all _ fun x => ?_)
    unfold U
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bE _) (bH _))) _
  have hu' := pin_test σ w J h R L hl hw hu hi
  refine ⟨g,hg,bg,(noisy_decomposition σ w J h R L hl hw hf hb est hH bH).trans_le ?_⟩
  exact add_le_add (noisy_variance σ w J h R L hl hw hf hb est) (hu'.symm.trans_le err)

/-- Project the independent site noises, compare the projected posterior
to the competitor on the full space, then average the projected noise out. -/
theorem risk (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    (disj : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0)
    {P : ProbabilityMeasure (I → ℝ)} (law : P.toMeasure = gibbsMeasure J h R (fun _ => L))
    {U : (I → ℝ) → ℝ} (hu : Measurable U) (bu : ∀ φ, |U φ| ≤ 1)
    {Z : (I → ℝ) → Vec q} (hz : Measurable Z)
    (hproj : ∀ φ, Posterior.project (weights σ) (rows σ b) (readPins σ φ) = Z φ)
    (w : Weight q) (hw : ∀ i, w.val i = k / ∑ j : Fixed m, m j.val * (b i j)^2)
    (agree : Posterior.Agrees P.toMeasure Z F U) :
    (∫ φ, (F φ - predictor 1 (Posterior.parameters P U Z w) (Z φ))^2 ∂P.toMeasure) ≤
      2 * square m (fun _ => C) / k + square m (fun _ => 2*C) / (d*a*k/8) := by
  let v := pinWeight σ hk hm
  have hv (i) : v.val i = k * weights σ i := rfl
  have hw' (i) : w.val i = k / ∑ j, weights σ j * (rows σ b i j)^2 := by
    rw [hw,← σ.sum_comp]
    rfl
  obtain ⟨g,hg,bg,err⟩ := competitor σ bl spin hl sym nn hk hm ha hd hc hr large
    cover est hf hb v hv
  have hi : MemLp F 2 P.toMeasure := MemLp.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun φ => by simpa using hb φ)
  have he := Posterior.project_risk_integrable (pos σ hm) hk
    (b := rows σ b) (fun i j hij x => disj i j hij (σ x)) hv hw'
    (readPins_continuous σ).measurable hz (ae_of_all _ hproj) hi hg bg
  refine (OptimalPrediction.optimal_prediction w hz hu (ae_of_all _ bu)
    hf (ae_of_all _ hb) agree hg bg).trans (he.2.2.symm.trans_le ?_)
  rw [law]
  exact err

end FibreVariance

end QuarticField
end
