-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SynchronousFibre
public import QuarticField.ProjectionLoss
public import QuarticField.PinCoordinates
public import QuarticField.NormalProjection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped RealInnerProductSpace
open Surface Surface.LocalizePredictor Surface.NormalProjection Surface.SynchronousFibre Denoise

namespace Inputs

end Inputs

namespace Surface.PinCoordinates
open DirectionBound NoisyResponse PinGradient WeightedCoordinates LatticeGibbs.Quartic
open FibreVariance (weights pos)
variable {I : Type} [Fintype I] {l q : ℕ} {m : I → ℝ}
    (σ : Fin l ≃ Fixed m) (hm : ∀ i, 0 ≤ m i)
    {J₀ : I → I → ℝ} {h r w : I → ℝ} {L k a d A M : ℝ} {b : Fin q → Fixed m → ℝ}
    {G : E l → E l} {B₀ : E l → E l → E l →L[ℝ] E l}
    {ι : E q →L[ℝ] E l} {π : E l →L[ℝ] E q} {Q W₀ G₀ : E l →L[ℝ] E l}

def density (J₀ : I → I → ℝ) (h r : I → ℝ) (L k : ℝ) (y : Vec l) :=
  convolution J₀ h r L m k (extendPins σ y)

theorem score (hl : 0 < L)
    (hg : ∀ x i, m i ≠ 0 →
      full σ hm (G x) i = drift J₀ h r L m k (full σ hm x) i)
    (x v : E l) :
    HasDerivAt (fun t : ℝ => Real.log (density σ J₀ h r L k
      (U (weights σ) (pos σ hm) (x + t • v)))) (k * ⟪v,G x⟫) 0 := by
  have eq (t : ℝ) : extendPins σ (U (weights σ) (pos σ hm) (x + t • v)) =
      Affine.move (full σ hm x) (full σ hm v) t := by
    change full σ hm (x + t • v) = _
    rw [map_add,map_smul]
    rfl
  have inner : ⟪v,G x⟫ =
      ∑ i, m i * full σ hm v i * drift J₀ h r L m k (full σ hm x) i := by
    rw [inner_full σ hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : m i = 0
    · rw [hi,zero_mul,zero_mul,zero_mul]
    rw [hg _ _ hi]
  simp only [density,eq,inner]
  exact drift_score J₀ h r m k (full σ hm x) (full σ hm v) hl

theorem tested_pin {F : (I → ℝ) → ℝ} (hl : 0 < L) (hk : 0 < k)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    {g : E q → ℝ}
    (ht : ProjectionLoss.Tested
      ((gibbsMeasure J₀ h r (fun _ => L)).prod (standard l))
      (fun x => e J₀ h r L m k (full σ hm ((U (weights σ) (pos σ hm)).symm
        (Posterior.observation (pinWeight σ hk hm) (readPins σ) x))) F)
      (fun x => π ((U (weights σ) (pos σ hm)).symm
        (Posterior.observation (pinWeight σ hk hm) (readPins σ) x))) g) :
    ProjectionLoss.Tested ((gibbsMeasure J₀ h r (fun _ => L)).prod (standard l))
      (fun x => F x.1) (fun x => π ((U (weights σ) (pos σ hm)).symm
        (Posterior.observation (pinWeight σ hk hm) (readPins σ) x))) g := by
  have := isProbabilityMeasure_gibbsMeasure J₀ h r (fun _ => L) (fun _ => hl)
  let Y := Posterior.observation (pinWeight σ hk hm) (readPins σ)
  have hy : Measurable Y := Posterior.observation_meas _ (readPins_continuous σ).measurable
  let V := U (weights σ) (pos σ hm)
  have he (y) : full σ hm (V.symm y) = extendPins σ y := by
    change extendPins σ (V (V.symm y)) = _
    rw [V.apply_symm_apply]
  have hs := e_condExp σ (pinWeight σ hk hm) J₀ h r L hl (fun _ => rfl) hf hb
  have hi : Integrable (fun x : (I → ℝ) × Vec l => F x.1)
      ((gibbsMeasure J₀ h r (fun _ => L)).prod (standard l)) :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa using hb x.1)
  have hY := ProjectionLoss.tested_of_condExp (p := fun y => e J₀ h r L m k (extendPins σ y) F)
    hy hi hs
  rintro u hu ⟨C,hc⟩
  refine Eq.trans ?_ (ht u hu ⟨C,hc⟩)
  have hm' : Measurable (fun y => u (π (V.symm y))) :=
    hu.comp (π.continuous.measurable.comp V.symm.toLinearMap.continuous_of_finiteDimensional.measurable)
  refine (hY _ hm' ⟨C,fun _ => hc _⟩).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change e _ _ _ _ _ _ _ F * u (π (V.symm (Y x))) =
    e _ _ _ _ _ _ (full σ hm (V.symm (Y x))) F * u (π (V.symm (Y x)))
  rw [he]

end Surface.PinCoordinates

end QuarticField
end
