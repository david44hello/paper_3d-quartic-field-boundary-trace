-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped Distributions ContDiff ENNReal

theorem measurable_observe (U : Set Space) : Measurable (observe U) := by
  exact Measurable.of_eval (fun f => measurable_pi_apply f.val)

theorem regionSigma_le (U : Set Space) : regionSigma U ≤ (inferInstance : MeasurableSpace Field) :=
  (measurable_observe U).comap_le

theorem measurable_boxField (n : ℕ) (B : Finset Site) : Measurable (boxField n B) := by
  unfold boxField
  fun_prop

theorem measurable_torusField (n s : ℕ) : Measurable (torusField n s) := by
  unfold torusField
  apply Measurable.of_eval
  intro f
  exact measurable_const.mul (Measurable.tsum (fun x => measurable_const.mul (measurable_pi_apply _)))

/-- Deterministic admissible pins are included as Dirac mixtures. -/
theorem deterministic_mixture (p : Parameters) (n : ℕ) (B : Finset Site)
    (η : Pins B) (hη : admissible n (B := B) η) :
    Mixture p n B ((pinned p n B η).map (boxField n B)) := by
  refine ⟨⟨Measure.dirac η, inferInstance⟩, ?_, ?_⟩
  · change ∀ᵐ z ∂Measure.dirac η, admissible n (B := B) z
    rw [ae_dirac_eq]
    exact hη
  · intro A hA
    change ((pinned p n B η : Measure (↥B → ℝ)).map (boxField n B)) A =
      ∫⁻ z, (pinned p n B z : Measure (↥B → ℝ)) (boxField n B ⁻¹' A) ∂Measure.dirac η
    rw [Measure.map_apply (measurable_boxField n B) hA, lintegral_dirac]

end QuarticField
end
