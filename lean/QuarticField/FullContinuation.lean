-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Susceptibility

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace ReferencePair
open Threshold PeriodicMass

/-- Subsequence compactness for each mass and side, as used in the
mass-continuation argument of Section 3.1. -/
def Precompact (p : Parameters) : Prop :=
  ∀ (m : ℝ) (s : ℕ), ∃ (σ : ℕ → ℕ) (P : State), StrictMono σ ∧
    LocalWeak (fun i => torusState {p with mass := m, field := 0} (σ i) s) P

def LargeMass (p : Parameters) : Prop :=
  ∀ᶠ j in atTop, ∃ u v : ℝ, u < v ∧ ∀ m ∈ Set.Ioo u v, ∃ P,
    LocalWeak (fun n => torusState {p with mass := m, field := 0} n (refIndex j)) P

variable {p : Parameters}

theorem continue_signed (h : Bound p) (s : ℕ) (F : Field → ℝ)
    (hf : ContinuousObservable F) {u v : ℝ} (huv : u < v)
    (hi : ∀ t ∈ Set.Ioo u v, ∃ P,
      LocalWeak (fun n => torusState {p with mass := t, field := 0} n s) P) :
    ∀ t, ∃ z, Tendsto (fun n => expectation (torusState {p with mass := t, field := 0} n s) F)
      atTop (𝓝 z) := by
  obtain ⟨M,hM⟩ := hf.2.1
  have hm := (abs_nonneg _).trans (hM 0)
  let f := fun (n : ℕ) (φ : Torus n s → ℝ) => F (torusField n s φ) + M
  have hb (n φ) : f n φ ∈ Set.Icc (0:ℝ) (2*M) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hM (torusField n s φ))
    unfold f; constructor <;> linarith
  have he (t : ℝ) (n : ℕ) :
      (∫ φ, f n φ ∂(torus p s n t).toMeasure) =
        expectation (torusState {p with mass := t, field := 0} n s) F + M := by
    have hi' : Integrable (fun φ => F (torusField n s φ)) (torus p s n t).toMeasure := by
      refine Integrable.of_bound (hf.1.comp (measurable_torusField n s)).aestronglyMeasurable M
        (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs]; exact hM _
    unfold f expectation torusState
    rw [integral_add hi' (integrable_const M), integral_const, probReal_univ, one_smul,
      ProbabilityMeasure.toMeasure_map, integral_map (measurable_torusField _ _).aemeasurable
        hf.1.aestronglyMeasurable]
    rfl
  have h0 (t : ℝ) (ht : t ∈ Set.Ioo u v) :
      ∃ x, Tendsto (fun n => ∫ φ, f n φ ∂(torus p s n t).toMeasure) atTop (𝓝 x) := by
    obtain ⟨P,hP⟩ := hi t ht
    simp_rw [he]
    exact ⟨_, (hP.2.2 F hf).add_const M⟩
  intro t
  obtain ⟨z,hz⟩ := continue_bounded h s f (by positivity : 0 ≤ 2*M)
    (fun n => (hf.1.comp (measurable_torusField n s)).add measurable_const) hb huv h0 t
  simp_rw [he] at hz
  exact ⟨z-M, by simpa only [add_sub_cancel_right] using hz.sub_const M⟩

/-- Full zero-field convergence from tightness and a large-mass open
interval on the same reference side. Continuation is applied separately
to all bounded local weak test functions. -/
theorem zero_field (h : Bound p) (hp : Precompact p) (hl : LargeMass p) : Converges p := by
  intro m
  filter_upwards [hl] with j hj
  obtain ⟨u,v,huv,hi⟩ := hj
  obtain ⟨σ,P,hσ,hP⟩ := hp m (refIndex j)
  refine ⟨P, hP.1, fun n => Evaluation.torus_law _ _ _, ?_⟩
  intro F hf
  obtain ⟨z,hz⟩ := continue_signed h (refIndex j) F hf huv hi m
  have he := tendsto_nhds_unique (hz.comp hσ.tendsto_atTop) (hP.2.2 F hf)
  rw [← he]
  exact hz

end ReferencePair

end QuarticField
end
