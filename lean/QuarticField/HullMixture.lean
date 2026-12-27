-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Convexity

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QuarticField

/-- Mix the witnessing pin laws with the same weights as the field laws.
The event identity is preserved for every measurable field event. -/
theorem Mix.mixture {p : Parameters} {n : ℕ} {B : Finset Site}
    {P Q S : State} {t : ℝ} (h : Mix P Q S t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : Mixture p n B P) (hq : Mixture p n B Q) : Mixture p n B S := by
  obtain ⟨μ, ha, hm⟩ := hp
  obtain ⟨ν, hb, hn⟩ := hq
  refine ⟨⟨_, Mix.probability μ ν ht⟩, ?_, ?_⟩
  · exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ha _, Measure.ae_smul_measure hb _⟩
  · intro A hA
    change S.toMeasure A = ∫⁻ η, (pinned p n B η).toMeasure (boxField n B ⁻¹' A)
      ∂(ENNReal.ofReal t • μ.toMeasure + ENNReal.ofReal (1 - t) • ν.toMeasure)
    rw [h, add_apply, smul_apply, smul_apply, hm A hA, hn A hA, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure]

namespace HullMixture

/-- One mixture realizes all coordinates simultaneously. The coefficients
may include either endpoint of the closed unit interval. -/
theorem convex {ι : Type*} (p : Parameters) (n : ℕ) (B : Finset Site)
    (F : ι → Field → ℝ) (hF : ∀ i, IncreasingCylinder (F i)) :
    Convex ℝ {y : ι → ℝ | ∃ P, Mixture p n B P ∧ ∀ i, expectation P (F i) = y i} := by
  rintro x ⟨P, hp, hx⟩ y ⟨Q, hq, hy⟩ a b ha hb hab
  have ht : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  obtain ⟨S, hs⟩ := Mix.exists_state P Q ht
  refine ⟨S, hs.mixture ht hp hq, ?_⟩
  intro i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← hx i, ← hy i, show b = 1 - a by linarith]
  simpa only [expectation, setIntegral_univ, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)] using
    hs.integral ((hF i).integrable P) ((hF i).integrable Q) univ

/-- Every point of the convex hull of admissible deterministic expectation
vectors is realized by a probability mixture on the very same box. -/
theorem realize_box {ι : Type*} (p : Parameters) (n : ℕ) (B : Finset Site)
    (F : ι → Field → ℝ) (hF : ∀ i, IncreasingCylinder (F i)) {y : ι → ℝ}
    (hy : y ∈ convexHull ℝ ((fun η : Pins B => fun i =>
      expectation (pinnedField p n B η) (F i)) '' {η | admissible n (B := B) η})) :
    ∃ P, Mixture p n B P ∧ ∀ i, expectation P (F i) = y i := by
  refine convexHull_min ?_ (convex p n B F hF) hy
  rintro _ ⟨η, hη, rfl⟩
  exact ⟨pinnedField p n B η, deterministic_mixture p n B η hη, fun _ => rfl⟩

/-- Section 5, finite families of cylinder tests on the mesh cube. -/
theorem realize (p : Parameters) (n R m : ℕ) (F : Fin m → Field → ℝ)
    (hF : ∀ i, IncreasingCylinder (F i)) {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ ((fun η : Pins (cube n R) => fun i =>
      expectation (pinnedField p n (cube n R) η) (F i)) ''
        {η | admissible n (B := cube n R) η})) :
    ∃ P, Mixture p n (cube n R) P ∧ ∀ i, expectation P (F i) = y i :=
  realize_box p n (cube n R) F hF hy

end HullMixture
end QuarticField
end
