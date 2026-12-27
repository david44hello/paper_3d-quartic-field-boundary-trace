-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.EndpointInput

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Mesh

/-- A target between the two scalar expectations is attained exactly.
The mixing coefficients can depend on the observable. -/
theorem pin_interpolation_exact (p : Parameters) (n R : ℕ) (F : Field → ℝ) {t : ℝ}
    (ht : t ∈ uIcc (expectation (fixedBox p n R false) F)
        (expectation (fixedBox p n R true) F)) :
    ∃ ν : ProbabilityMeasure (Pins (cube n R)),
      (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      Integrable (fun η => expectation (pinnedField p n (cube n R) η) F) ν.toMeasure ∧
      (∫ η, expectation (pinnedField p n (cube n R) η) F ∂ν.toMeasure) = t := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨a, b, ha, hb, hab, he⟩ := ht
  let V := fun η => expectation (pinnedField p n (cube n R) η) F
  let atom (w : ℝ) (d : Bool) := ENNReal.ofReal w • Measure.dirac (fixedPins n R d)
  have prob : IsProbabilityMeasure (atom a false + atom b true) := by
    constructor
    unfold atom
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one]
  have adm (w : ℝ) (d : Bool) : ∀ᵐ η ∂atom w d, admissible n η := by
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact fixed_admissible n R d
  have int (w : ℝ) (d : Bool) : Integrable V (atom w d) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have eval (w : ℝ) (hw : 0 ≤ w) (d : Bool) :
      (∫ η, V η ∂atom w d) = w * expectation (fixedBox p n R d) F := by
    unfold atom
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw]
    rfl
  refine ⟨⟨_, prob⟩, ae_add_measure_iff.mpr ⟨adm a false, adm b true⟩,
    integrable_add_measure.mpr ⟨int a false, int b true⟩, ?_⟩
  change (∫ η, V η ∂(atom a false + atom b true)) = t
  rw [integral_add_measure (int a false) (int b true), eval a ha, eval b hb]
  exact he

/-- The single-mesh conclusion of `InteriorApprox` from one scalar approximation. -/
theorem pin_interpolation (p : Parameters) (n R : ℕ) (F : Field → ℝ) (P : State) {ε t : ℝ}
    (ht : t ∈ uIcc (expectation (fixedBox p n R false) F)
        (expectation (fixedBox p n R true) F)) (herr : |expectation P F - t| ≤ ε) :
    ∃ ν : ProbabilityMeasure (Pins (cube n R)),
      (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      Integrable (fun η => expectation (pinnedField p n (cube n R) η) F) ν.toMeasure ∧
      |expectation P F - ∫ η, expectation (pinnedField p n (cube n R) η) F ∂ν.toMeasure| ≤ ε := by
  obtain ⟨ν, ha, hi, he⟩ := pin_interpolation_exact p n R F ht
  exact ⟨ν, ha, hi, by rw [he]; exact herr⟩

/-- Converse to `InteriorApprox.upper`. The two signed bounds can use
different thresholds, since only their eventual intersection is needed. -/
theorem InteriorApprox.of_upper {p : Parameters} {K : Specification}
    (h : ∀ P, DLR p K P → ∀ F, IncreasingCylinder F → ∀ b, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop, value b P F ≤ value b (fixedBox p n R b) F + ε) :
    InteriorApprox p K := by
  intro P hp F hf ε hε
  filter_upwards [h P hp F hf false ε hε, h P hp F hf true ε hε] with R hlo hhi
  filter_upwards [hlo, hhi] with n hl hu
  simp only [value, Bool.false_eq_true, ↓reduceIte] at hl hu
  rcases lt_or_ge (expectation P F) (expectation (fixedBox p n R false) F) with h₁ | h₁
  · apply pin_interpolation p n R F P left_mem_uIcc
    rw [abs_of_neg (sub_neg.mpr h₁)]
    linarith only [hl]
  rcases lt_or_ge (expectation (fixedBox p n R true) F) (expectation P F) with h₂ | h₂
  · apply pin_interpolation p n R F P right_mem_uIcc
    rw [abs_of_pos (sub_pos.mpr h₂)]
    linarith only [hu]
  exact pin_interpolation p n R F P (mem_uIcc_of_le h₁ h₂) (by simpa using hε.le)

end QuarticField.Mesh
end
