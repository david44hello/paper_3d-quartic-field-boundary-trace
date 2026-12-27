-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ProjectionLoss
public import QuarticField.NormalProjection
public import QuarticField.NetRisk

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace QuarticField.NoiseAverage
open Denoise PinGradient NoisyResponse SoftHessian Surface LatticeGibbs.Quartic
open Surface.NormalProjection (E)
open Surface.LocalizePredictor (Estimates Retains averaged average_retained)
open FibreVariance (weights rows)

variable {I : Type} [Fintype I] {m : I → ℝ} {r q : ℕ} (σ : Fin r ≃ Fixed m)
  {J : I → I → ℝ} {h R : I → ℝ} {L k a d A Arow C D K : ℝ} {b : Fin q → Fixed m → ℝ}
  {v : (I → ℝ) → ℝ} {α : Vec r → E q} {t : E q → Vec q} {p : E q → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : E q → H} {W : H →L[ℝ] H} {P : E q →L[ℝ] E q}
  {X : (I → ℝ) → E q} {noise : Vec r → E q}

theorem cost_nonneg (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (C : ℝ) :
    0 ≤ NetRisk.cost C a d (∑ i, m i) := by
  have htotal := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hm i)
  unfold NetRisk.cost
  positivity

/-- The noisy estimate lives on the original product space. An almost
sure identification of observations suffices for both integrability and
the risk comparison. -/
theorem noisy_loss (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + Arow * Real.sqrt k / k^2)
    (large : (8*Arow / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k v C) (hv : Measurable v) (bv : ∀ φ, |v φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val)
    (mα : Measurable α) (mt : Measurable t)
    (decode : ∀ y, Posterior.project (weights σ) (rows σ b) y = t (α y))
    (hp : Estimates ι W p k 1 A D)
    (tested : ProjectionLoss.Tested ((gibbsMeasure J h R (fun _ => L)).prod (standard r))
      (fun x => v x.1) (fun x => α (Posterior.observation w (readPins σ) x)) p)
    (he : ∀ᵐ x ∂(gibbsMeasure J h R (fun _ => L)).prod (standard r),
      X x.1 + noise x.2 = α (Posterior.observation w (readPins σ) x)) :
    let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
    Integrable (fun x => (v x.1 - p (X x.1 + noise x.2)) ^ 2) μ ∧
    (∫ x, (v x.1 - p (X x.1 + noise x.2)) ^ 2 ∂μ) ≤
      NetRisk.cost C a d (∑ i, m i) / k := by
  intro μ
  obtain ⟨hi, hbound⟩ := ProjectionLoss.risk_tested σ bl spin hl sym nn hp.positive
    hm ha hd hc hr large cover est hv bv w hw mα mt decode hp.cont.measurable hp.bounded tested
  have eq : (fun x => (v x.1 - p (X x.1 + noise x.2)) ^ 2) =ᵐ[μ]
      (fun x => (v x.1 - p (α (Posterior.observation w (readPins σ) x))) ^ 2) := by
    filter_upwards [he] with x hx
    simp only [hx]
  exact ⟨hi.congr eq.symm, (integral_congr_ae eq).trans_le
    (hbound.trans_eq (NetRisk.cost_eq m _ C a d k rfl))⟩

/-- Clean prediction using only the retained coordinates. The averaging
uses the same noise law as the fibre experiment. The mask bound and the
global Lipschitz bound have the original constant A. -/
theorem exists_predictor (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hk : 1 ≤ k) (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + Arow * Real.sqrt k / k^2)
    (large : (8*Arow / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k v C) (hv : Measurable v) (bv : ∀ φ, |v φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val)
    (mα : Measurable α) (mt : Measurable t)
    (decode : ∀ y, Posterior.project (weights σ) (rows σ b) y = t (α y))
    (hp : Estimates ι W p k 1 A D)
    (tested : ProjectionLoss.Tested ((gibbsMeasure J h R (fun _ => L)).prod (standard r))
      (fun x => v x.1) (fun x => α (Posterior.observation w (readPins σ) x)) p)
    (he : ∀ᵐ x ∂(gibbsMeasure J h R (fun _ => L)).prod (standard r),
      X x.1 + noise x.2 = α (Posterior.observation w (readPins σ) x))
    (ret : Retains ι W P)
    (hX : AEStronglyMeasurable X (gibbsMeasure J h R (fun _ => L)))
    (hnoise : AEStronglyMeasurable noise (standard r))
    (hi : Integrable (fun x => ‖X x.1 + noise x.2‖ ^ 2)
      ((gibbsMeasure J h R (fun _ => L)).prod (standard r)))
    (hmoment : (∫ x, ‖X x.1 + noise x.2‖ ^ 2
      ∂(gibbsMeasure J h R (fun _ => L)).prod (standard r)) ≤ K * k) :
    let μ := gibbsMeasure J h R (fun _ => L)
    ∃ g : E q → ℝ, (∀ z, g (P z) = g z) ∧ (∀ z, |g z| ≤ 1) ∧
      (∀ x y, |g x - g y| ≤ A * ‖P (x - y)‖) ∧ LipschitzWith A.toNNReal g ∧
      Integrable (fun φ => (v φ - g (X φ)) ^ 2) μ ∧
      (∫ φ, (v φ - g (X φ)) ^ 2 ∂μ) ≤
        (2 * NetRisk.cost C a d (∑ i, m i) + 2 * D ^ 2 * K) * k ^ (-(1/3 : ℝ)) := by
  intro μ
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure J h R (fun _ => L) (fun _ => hl)
  obtain ⟨hold, hrisk⟩ := noisy_loss σ bl spin hl sym nn hm ha hd hc hr large cover est
    hv bv w hw mα mt decode hp tested he
  obtain ⟨bound, mask, lip⟩ := hp.average_bounds ret hnoise
  refine ⟨averaged (standard r) noise P p, average_retained ret _ _ _, bound, mask, lip, ?_⟩
  exact hp.average_rate (μ := μ) (C := K) ret hnoise hX hv.aestronglyMeasurable
    hi hmoment hold hk (cost_nonneg hm ha hd C) hrisk

end QuarticField.NoiseAverage
end
