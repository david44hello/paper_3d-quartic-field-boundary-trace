-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinOrder
public import QuarticField.Orthants

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped ContDiff

theorem jet_smul (c : ℝ) (f : Test) : jet (c • f) = c • jet f := by
  funext j
  have h1 : ⇑(jet f j) =ᵐ[volume] iteratedFDeriv ℝ j.val f := MemLp.coeFn_toLp _
  have h2 : ⇑(jet (c • f) j) =ᵐ[volume] iteratedFDeriv ℝ j.val (c • f) :=
    MemLp.coeFn_toLp _
  rw [Pi.smul_apply]
  apply Lp.ext
  refine h2.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [h1] with x hx
  rw [Pi.smul_apply, hx]
  exact iteratedFDeriv_const_smul_apply ((f.contDiff.of_le (by simp)).contDiffAt)

/-- Uniform local convergence on test balls implies convergence on
each fixed test, including tests of norm greater than one. -/
theorem LocalConvergence.test {X : ℕ → Field} {Y : Field} (h : LocalConvergence X Y)
    (hx : ∀ n, LocallyHMinus3 (X n)) (hy : LocallyHMinus3 Y) (f : Test) :
    Tendsto (fun n => X n f) atTop (𝓝 (Y f)) := by
  let r := (1 + sobolev3 f)⁻¹
  have hf : 0 ≤ sobolev3 f := norm_nonneg _
  have hr : 0 < r := by unfold r; positivity
  have hc : sobolev3 (r • f) ≤ 1 := by
    rw [sobolev3, jet_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (1 + sobolev3 f)⁻¹ * sobolev3 f ≤ 1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hs : r • f ∈ regionTests (tsupport f) := tsupport_smul_subset_right (fun _ => r) f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ f.hasCompactSupport (r*ε) (mul_pos hr hε)] with n hn
  have he := hn _ hs hc
  rw [(hx n).2.1, hy.2.1, ← mul_sub, abs_mul, abs_of_pos hr] at he
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left he hr.le

theorem IncreasingCylinder.bound {F : Field → ℝ} (h : IncreasingCylinder F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X, |F X| ≤ M := by
  obtain ⟨_,f,g,_,_,_,⟨C,hC⟩,rfl⟩ := h
  exact ⟨C, (abs_nonneg _).trans (hC 0).1, fun X => (hC _).1⟩

theorem IncreasingCylinder.observable {F : Field → ℝ} (h : IncreasingCylinder F) :
    ContinuousObservable F := by
  obtain ⟨M,_,hM⟩ := h.bound
  refine ⟨PinOrder.meas h, ⟨M,hM⟩, ?_⟩
  obtain ⟨_,f,g,_,_,hg,_,rfl⟩ := h
  intro X Y hx hy h
  exact (hg.continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => h.test hx hy (f i))

theorem LocalWeak.cylinder {P : ℕ → State} {Q : State} (h : LocalWeak P Q)
    {F : Field → ℝ} (hf : IncreasingCylinder F) :
    Tendsto (fun i => expectation (P i) F) atTop (𝓝 (expectation Q F)) :=
  h.2.2 F hf.observable

theorem LocalWeak.subseq {P : ℕ → State} {Q : State} (h : LocalWeak P Q)
    {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) : LocalWeak (P ∘ σ) Q :=
  ⟨h.1, fun _ => h.2.1 _, fun F hf => (h.2.2 F hf).comp hs⟩

theorem Below.closed {P Q : ℕ → State} {p q : State}
    (hp : LocalWeak P p) (hq : LocalWeak Q q)
    (h : ∀ᶠ n in atTop, Below (P n) (Q n)) : Below p q := by
  apply Below.iff_expectation.mpr
  intro F hf
  exact le_of_tendsto_of_tendsto (hp.cylinder hf) (hq.cylinder hf)
    (h.mono fun _ ht => Below.iff_expectation.mp ht F hf)

theorem FieldLaw.integrate {P : State} {ν : ProbabilityMeasure SobolevField}
    (h : ν.map Subtype.val = P) {F : Field → ℝ} (hf : Measurable F) :
    expectation P F = ∫ X : SobolevField, F X.val ∂ν.toMeasure := by
  rw [← h, expectation, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]

end QuarticField
end
