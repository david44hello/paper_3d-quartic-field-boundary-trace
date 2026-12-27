-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodTest
public import QuarticField.FourthMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace ReferencePair
open PeriodicMass Threshold Inputs

def capped (f : Test) (B : ℝ) := fun X : Field => min (X f ^ 2) B

theorem capped_continuous (f : Test) {B : ℝ} (hb : 0 < B) :
    ContinuousObservable (capped f B) := by
  refine ⟨by unfold capped; fun_prop, ⟨B, fun X => ?_⟩, ?_⟩
  · rw [capped, abs_of_nonneg (le_min (sq_nonneg _) hb.le)]
    exact min_le_right _ _
  · intro X Y hx hy ht
    exact ((ht.test hx hy f).pow 2).min tendsto_const_nhds

theorem cap_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {M B : ℝ} (hb : 0 < B) (hx : MemLp (fun t => X t ^ 2) 2 μ)
    (hM : (∫ t, (X t ^ 2)^2 ∂μ) ≤ M) :
    |(∫ t, X t ^ 2 ∂μ) - ∫ t, min (X t ^ 2) B ∂μ| ≤ M / B := by
  have hi := hx.integrable (by norm_num)
  have hj : Integrable (fun t => min (X t^2) B) μ := by
    have hm : AEStronglyMeasurable (fun t => min (X t^2) B) μ :=
      hi.aestronglyMeasurable.inf aestronglyMeasurable_const
    refine Integrable.of_bound hm B (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hb.le)]
    exact min_le_right _ _
  rw [← integral_sub hi hj]
  have h : ∀ᵐ t ∂μ, ‖X t ^ 2 - min (X t^2) B‖ ≤ (X t ^ 2)^2 / B := by
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), le_div_iff₀ hb]
    rcases le_total (X t ^ 2) B with ht|ht
    · rw [min_eq_left ht, sub_self, zero_mul]; exact sq_nonneg _
    · rw [min_eq_right ht]; nlinarith [sq_nonneg (X t^2 - B/2)]
  have ha := norm_integral_le_of_norm_le (hx.integrable_sq.div_const B) h
  rw [Real.norm_eq_abs, integral_div] at ha
  exact ha.trans (div_le_div_of_nonneg_right hM hb.le)

theorem cauchy_of_caps {u : ℕ → ℝ} {M : ℝ}
    (h : ∀ B : ℝ, 0 < B → ∃ v : ℕ → ℝ, CauchySeq v ∧
      ∀ᶠ n in atTop, |u n - v n| ≤ M / B) :
    ∃ t, Tendsto u atTop (𝓝 t) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  let B := 4*(|M|+1)/ε
  have hb : 0 < B := by unfold B; positivity
  have hε : M/B ≤ ε/4 := by
    rw [div_le_iff₀ hb]
    unfold B
    field_simp
    linarith [le_abs_self M]
  obtain ⟨v,hv,hc⟩ := h B hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hv _ (half_pos he)
  refine ⟨max N k, ?_⟩
  intro i hi j hj
  have hs := hk i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  refine (dist_triangle (u i) (v i) (u j)).trans_lt ?_
  have ht := dist_triangle (v i) (v j) (u j)
  rw [dist_comm (v j), Real.dist_eq (u j) (v j)] at ht
  rw [Real.dist_eq (u i) (v i)]
  linarith only [ht,hs,hε,hN i ((le_max_left _ _).trans hi),hN j ((le_max_left _ _).trans hj)]

def Converges (p : Parameters) : Prop :=
  ∀ m : ℝ, ∀ᶠ j in atTop, ∃ P, LocalWeak
    (fun n => torusState {p with mass := m, field := 0} n (refIndex j)) P

theorem fixed {p : Parameters} (h : Bound p) (input : Lebowitz) (t : Converges p) :
    fixedLimits p := by
  intro m
  filter_upwards [t m] with j hj
  obtain ⟨P,hP⟩ := hj
  let s := refIndex j
  obtain ⟨M,hM⟩ := moment_fourth h input m s
  apply cauchy_of_caps (M := M)
  intro B hb
  let F := capped (PeriodTest.normalized s) B
  have hf := capped_continuous (PeriodTest.normalized s) hb
  have ht := hP.2.2 F hf
  refine ⟨_,ht.cauchySeq,?_⟩
  filter_upwards [hM] with n hn
  have eq : (∫ X, F X ∂(torusState {p with mass := m, field := 0} n s).toMeasure) =
      ∫ φ, min (PeriodicMass.average s n φ ^ 2) B ∂(torus p s n m).toMeasure := by
    rw [torusState, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_torusField n s).aemeasurable hf.1.aestronglyMeasurable]
    simp only [capped, PeriodTest.recover, torus]
  change |spatialSecond p m n s - (∫ X, F X ∂(torusState {p with mass := m, field := 0} n s).toMeasure)| ≤ _
  rw [eq, Critical.spatial_eq]
  simp_rw [Critical.torus_mean]
  exact cap_error hb hn.1 hn.2

/-- Susceptibility part of Theorem 7.1. In addition to the named outside
estimates, only the fixed-side pair bound and weak convergence of the
zero-field reference volumes are needed. -/
theorem threshold {p : Parameters} (hz : ZhaoEstimates p) (hc : CriticalScales p)
    (spin : SpinInequalities) (pair : PairInequalities) (four : Lebowitz)
    (bonds : AddBonds) (field : EnlargeMean) (h : Bound p) (t : Converges p) :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
    hotMasses p = Ioi (criticalMass p) ∧ Tendsto (adjusted p) atTop (𝓝 (criticalMass p)) :=
  criterion hz (comparison pair p) (fixed h four t) h.finite
    (Critical.inner_cube spin pair bonds field hc)
    (fun a => Eventually.of_forall fun _ => h.diagonal pair a _)
    (fun a => Eventually.of_forall fun _ => moment_fourth h four a _)

end ReferencePair

end QuarticField
end
