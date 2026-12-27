-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FibreEquilibrium

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped RealInnerProductSpace
open Surface Surface.LocalizePredictor Surface.NormalProjection Surface.SynchronousFibre Denoise

namespace Surface.PinCoordinates
open DirectionBound NoisyResponse PinGradient WeightedCoordinates LatticeGibbs.Quartic
open FibreVariance (weights pos)
variable {I : Type} [Fintype I] {l q : ℕ} {m : I → ℝ}
    (σ : Fin l ≃ Fixed m) (hm : ∀ i, 0 ≤ m i)
    {J₀ : I → I → ℝ} {h r w : I → ℝ} {L k a d A M : ℝ} {b : Fin q → Fixed m → ℝ}
    {G : E l → E l} {B₀ : E l → E l → E l →L[ℝ] E l}
    {ι : E q →L[ℝ] E l} {π : E l →L[ℝ] E q} {Q W₀ G₀ : E l →L[ℝ] E l}

/-- From the equilibrium input to a predictor tested against *all*
bounded measurable functions of the projected observations. The
decay estimate comes from the deterministic coupled drift analysis. -/
theorem coupled_prediction (src : Inputs.FibreEquilibrium)
    (rep : Realizes J₀ h r m L k (full σ hm) B₀)
    (rows : Rows J₀ r m L k A)
    (hg : ∀ x i, m i ≠ 0 → full σ hm (G x) i = drift J₀ h r L m k (full σ hm x) i)
    (patch : PatchFibre J₀ r m L k A a d (full σ hm) Q b)
    (hi : Isometry ι) (had : ContinuousLinearMap.adjoint ι = π) (hQ : Q = 1 - ι.comp π)
    (comm : Commute Q W₀)
    (hw : ∀ x i, m i ≠ 0 → full σ hm (W₀ x) i = w i * full σ hm x i)
    (hM : 0 ≤ M)
    (moment : ∀ i, m i ≠ 0 → row m (second w (fun u v => k * penalized J₀ r L m k u v)) i
      ≤ M * k ^ (-(2/3 : ℝ)))
    {F : (I → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    {g : E l} (test : TestData Q W₀ G₀ WeightedCoordinates.J g
      (fun x => e J₀ h r L m k (full σ hm x) F) k (Real.sqrt (2*M)) M 1) :
    let w₀ := pinWeight σ rows.positive hm
    let Y := Posterior.observation w₀ (readPins σ)
    let μ := (gibbsMeasure J₀ h r (fun _ => L)).prod (standard l)
    ∃ p : E q → ℝ, Estimates ι W₀ p k 1 (ordinaryFactor (d*a/8) g)
      (distantFactor (d*a/8) (Real.sqrt (2*M)) M g) ∧
      ProjectionLoss.Tested μ (fun x => F x.1)
        (fun x => π ((U (weights σ) (pos σ hm)).symm (Y x))) p := by
  intro w₀ Y μ
  have hl := rows.quartic
  have hk := rows.positive
  have := isProbabilityMeasure_gibbsMeasure J₀ h r (fun _ => L) (fun _ => hl)
  have hY : Measurable Y := Posterior.observation_meas _ (readPins_continuous σ).measurable
  have inc := rep.increments hl hg
  have hc := Posterior.normalizer_pos w₀
  have hw₀ (i) : w₀.val i = k * m (σ i).val := rfl
  have hp : Continuous (density σ J₀ h r L k) := by
    have eq : density σ J₀ h r L k = fun y => pinDensity σ w₀ J₀ h r L k y /
        Posterior.normalizer w₀ := by
      funext y
      rw [pinDensity,mul_div_cancel_left₀ _ hc.ne']
      rfl
    rw [eq]
    exact (pinDensity_continuous σ w₀ J₀ h r L hl hw₀).div_const _
  have ha := patch.area
  have hd := patch.lower
  obtain ⟨law,prob,cond,Ξ,mΞ,ν,hν,paths⟩ :=
    src μ Y (U (weights σ) (pos σ hm)) (density σ J₀ h r L k)
      (Posterior.normalizer w₀) k (d*a/8) ι π Q G hY hc hk (by positivity) hp
      (fun y => convolution_pos J₀ h r L m k _ hl)
      (noisy_map σ w₀ J₀ h r L hl hw₀) hi had hQ
      (score σ hm hl hg) (rep.lipschitz rows inc) (rep.dissipative rows inc patch)
  have hs := synchronous rep rows inc patch comm hw hM moment paths
  exact ⟨_,predictor_estimates test hi hs,
    tested_pin σ hm hl hk hf hb (cond _ test.cont test.bounded)⟩

end Surface.PinCoordinates

end QuarticField
end
