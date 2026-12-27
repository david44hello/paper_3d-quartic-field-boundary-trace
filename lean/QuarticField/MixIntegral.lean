-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.MixIntegral

open LatticeGibbs.Quartic

variable (p : Parameters) (n : ℕ) (B : Finset Site)

/-- The expectation of a fixed measurable function depends measurably on the pins. -/
theorem mean_measurable {G : (↥B → ℝ) → ℝ} (hg : Measurable G) :
    Measurable (fun η : Pins B => ∫ φ, G φ ∂(pinned p n B η).toMeasure) := by
  let w : Pins B → (↥B → ℝ) → ℝ := fun η =>
    weight (interaction n (fun x y : ↥B => adj x.val y.val))
      (fun x => mesh n ^ 3 * p.field +
        ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y)
      (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
  have hw : Continuous (Function.uncurry w) := by
    unfold w Function.uncurry weight logWeight
    fun_prop
  have hn : Measurable (fun η => ∫ φ, w η φ * G φ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact hw.measurable.mul (hg.comp measurable_snd)
  have hd : Measurable (fun η => ∫ φ, w η φ) :=
    hw.stronglyMeasurable.integral_prod_right.measurable
  have eq (η : Pins B) : (∫ φ, G φ ∂(pinned p n B η).toMeasure) =
      (∫ φ, w η φ * G φ) / ∫ φ, w η φ :=
    integral_gibbsMeasure _ _ _ _
      (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) G
  rw [funext eq]
  exact hn.div hd

/-- The pinned laws form a measurable family of measures. -/
theorem pinned_measurable :
    Measurable (fun η : Pins B => (pinned p n B η).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have eq (η : Pins B) : (pinned p n B η).toMeasure A =
      ENNReal.ofReal (∫ φ, A.indicator 1 φ ∂(pinned p n B η).toMeasure) := by
    rw [integral_indicator_one hA, ofReal_measureReal]
  rw [funext eq]
  exact (mean_measurable p n B (measurable_one.indicator hA)).ennreal_ofReal

/-- The identity for events defining a mixture extends to measurable functions
with values in the unit interval. -/
theorem average {p : Parameters} {n : ℕ} {B : Finset Site} {P : State}
    (h : Mixture p n B P) {F : Field → ℝ} (hf : Measurable F)
    (hb : ∀ X, F X ∈ Set.Icc 0 1) :
    ∃ ν : ProbabilityMeasure (Pins B), (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      Integrable (fun η => ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure)
        ν.toMeasure ∧
      (∫ X, F X ∂P.toMeasure) =
        ∫ η, ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure ∂ν.toMeasure := by
  obtain ⟨ν, ha, hm⟩ := h
  have hbox := measurable_boxField n B
  have hg : Measurable (fun φ => F (boxField n B φ)) := hf.comp hbox
  have hv := mean_measurable p n B hg
  have h0 (η : Pins B) : 0 ≤ ∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure :=
    integral_nonneg fun φ => (hb _).1
  have h1 (η : Pins B) : ‖∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (pinned p n B η).toMeasure)
        (f := fun φ => F (boxField n B φ)) (C := 1) (ae_of_all _ fun φ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2))
  refine ⟨ν, ha, Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ h1), ?_⟩
  let κ : Pins B → Measure Field := fun η => (pinned p n B η).toMeasure.map (boxField n B)
  have hκ : Measurable κ := (Measure.measurable_map _ hbox).comp (pinned_measurable p n B)
  have hP : P.toMeasure = ν.toMeasure.bind κ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable, hm A hA]
    exact lintegral_congr fun η => (Measure.map_apply hbox hA).symm
  have inner (η : Pins B) : (∫⁻ X, ENNReal.ofReal (F X) ∂κ η) =
      ENNReal.ofReal (∫ φ, F (boxField n B φ) ∂(pinned p n B η).toMeasure) := by
    rw [lintegral_map hf.ennreal_ofReal hbox]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun φ => (hb _).1)).symm
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun X => (hb X).1)
      hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hv.aestronglyMeasurable,
    hP, Measure.lintegral_bind hκ.aemeasurable hf.ennreal_ofReal.aemeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr inner)

end QuarticField.MixIntegral
end
