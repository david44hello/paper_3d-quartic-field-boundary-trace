-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CompareLaws
public import QuarticField.SmearLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology NNReal
namespace QuarticField.Recenter

open Buffered Comparison
variable {p : Parameters} {U : Set Space} {s : ℕ}

/-- Both tori use the same translated block, chosen on the smaller side.
The mesh threshold is independent of the larger side and the observation. -/
theorem paired_tori (spin : Inputs.SpinInequalities) (fixed : FixedDistance p)
    (hs : Encloses U s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≥ s, ∀ F : Inside U → ℝ,
      Measurable F → (∀ y, F y ∈ Icc 0 1) →
      Within C ε (E U F (torusState p n t)) (E U F (torusState p n s)) := by
  obtain ⟨z, r, K, hk, hsub, hchart⟩ := chart hs
  obtain ⟨C, hC, hc⟩ :=
    local_comparison p spin fixed hk Metric.isOpen_ball Metric.isBounded_ball hsub
  refine ⟨C, hC, fun ε he => ?_⟩
  filter_upwards [hc ε he, hchart, Cut.small_field p.field] with n hn hg hfield
  obtain ⟨B, hB⟩ := sites n (Metric.isBounded_ball (x := (0 : Space)) (r := r))
  have fit := fits hg.1 hB
  have hb (x) (hx : point n x ∈ U) : x - offset n z ∈ B :=
    (hB _).mpr (hsub (subset_closure (hg.2 x hx)))
  intro t ht F hf hF
  have hper : period n s ≤ period n t := by unfold period side; gcongr
  have fit' : TorusChart.Fits n t B := fun i hi => (fit i hi).trans_le hper
  unfold E
  rw [torus_integral p fit' hb hf, torus_integral p fit hb hf]
  have hP := (Buffered.torus fit' hfield).mixed
  have hQ := (Buffered.torus fit hfield).mixed
  have htest : LocalTest n B K (F ∘ read n B (offset n z) U) := test hf hF hg.2
  exact ⟨hn B hB _ _ hP hQ _ htest, hn B hB _ _ hQ hP _ htest⟩

private theorem marginal_le_of_E {A B : ℕ → State} {P Q : State} {C : ℝ≥0}
    (hP : LocalWeak A P) (hQ : LocalWeak B Q)
    (h : ∀ F : Inside U → ℝ, Measurable F → (∀ y, F y ∈ Icc 0 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, E U F (A j) ≤ C * E U F (B j) + ε) :
    marginal P U ≤ C • marginal Q U :=
  DensityPass.marginal_le_of_cylinders hP hQ fun I g hg =>
    h _ (DensityPass.cylinderTest_measurable I g) fun _ =>
      ⟨NNReal.coe_nonneg _, by exact_mod_cast hg _⟩

/-- Both local dominations hold with one constant for every convergent
sequence whose sides eventually enclose the smaller chart. -/
theorem torus_limits (spin : Inputs.SpinInequalities) (fixed : FixedDistance p)
    (hs : Encloses U s) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ a t : ℕ → ℕ, Tendsto a atTop atTop →
      (∀ᶠ j in atTop, s ≤ t j) → ∀ P Q : State,
      LocalWeak (fun j => torusState p (a j) (t j)) P → Reference p s Q →
      marginal P U ≤ C • marginal Q U ∧ marginal Q U ≤ C • marginal P U := by
  obtain ⟨C, hC, hpair⟩ := paired_tori spin fixed hs
  have hpos : 0 < C := by
    obtain ⟨n, hn⟩ := (hpair (1/2) (by norm_num)).exists
    have h := (hn s le_rfl (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)).1
    simp only [E, integral_const, probReal_univ, one_smul, mul_one] at h
    linarith only [h]
  refine ⟨⟨C, hC⟩, hpos, fun a t ha ht P Q hP hQ => ?_⟩
  have hsmall := hQ.2.subseq ha
  constructor
  · apply marginal_le_of_E hP hsmall
    intro F hf hb ε he
    filter_upwards [ha.eventually (hpair ε he), ht] with j hj hle
    exact (hj (t j) hle F hf hb).1
  · apply marginal_le_of_E hsmall hP
    intro F hf hb ε he
    filter_upwards [ha.eventually (hpair ε he), ht] with j hj hle
    exact (hj (t j) hle F hf hb).2

/-- The constant is chosen before the larger side and both reference laws. -/
theorem reference_compare (spin : Inputs.SpinInequalities) (fixed : FixedDistance p)
    (hs : Encloses U s) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ t ≥ s, ∀ P Q : State, Reference p t P → Reference p s Q →
      marginal P U ≤ C • marginal Q U ∧ marginal Q U ≤ C • marginal P U := by
  obtain ⟨C, hC, h⟩ := torus_limits spin fixed hs
  exact ⟨C, hC, fun t ht P Q hP hQ =>
    h id (fun _ => t) tendsto_id (Eventually.of_forall fun _ => ht) P Q hP.2 hQ⟩

end QuarticField.Recenter

namespace QuarticField.SmearLimit

/-- Transfer integrability and the fourth moment through a local marginal bound. -/
theorem FourthAt.of_marginal_le {U : Set Space} {P Q : State} {f : Test} {B : ℝ}
    {C : ℝ≥0} (hQ : FourthAt Q f B) (hf : tsupport f ⊆ U)
    (hle : marginal P U ≤ C • marginal Q U) : FourthAt P f (C * B) := by
  let i : ↥(regionTests U) := ⟨f, hf⟩
  let G := fun y : Inside U => y i ^ 4
  have hm : Measurable G := (measurable_pi_apply i).pow_const 4
  have hi (S : State) : Integrable G (marginal S U) ↔
      Integrable (fun X => X f ^ 4) S.toMeasure :=
    integrable_map_measure hm.aestronglyMeasurable (measurable_observe U).aemeasurable
  have he (S : State) : (∫ y, G y ∂marginal S U) = ∫ X, X f ^ 4 ∂S.toMeasure :=
    integral_map (measurable_observe U).aemeasurable hm.aestronglyMeasurable
  have hint : Integrable G (C • marginal Q U) := ((hi Q).mpr hQ.1).smul_measure_nnreal
  refine ⟨(hi P).mp (hint.mono_measure hle), ?_⟩
  have hnn (y : Inside U) : 0 ≤ G y := by unfold G; positivity
  have h := integral_mono_measure hle (ae_of_all _ hnn) hint
  rw [integral_smul_nnreal_measure, he P, he Q] at h
  exact h.trans (mul_le_mul_of_nonneg_left hQ.2 C.coe_nonneg)

/-- For each signed smear choose one reference enclosing its support.
Its fixed-side bound and the local comparison constant control every
eventual reference even when the sides are not monotone. -/
theorem uniform_reference_fourth {p : Parameters} {sides : ℕ → ℕ} {T : ℕ → State}
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (h0 : p.field = 0) (chartMoments : Inputs.ChartMoments p)
    (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) :
    ∀ f : Test, Fourth T f := by
  intro f
  obtain ⟨j₀, hQ, hf⟩ := (href.and (chart_eventually hs f)).exists
  obtain ⟨B, hB⟩ := fourth_of_chart h0 chartMoments hf
  have h4 : FourthAt (T j₀) f B := fourth_limit hQ.2 hB
  have hen : Encloses (tsupport f) (sides j₀) :=
    ⟨0, by rw [(isClosed_tsupport f).closure_eq]; exact hf⟩
  obtain ⟨C, _, hc⟩ := Recenter.reference_compare spin fixed hen
  refine ⟨C * B, ?_⟩
  filter_upwards [href, hs.eventually (eventually_ge_atTop (side (sides j₀) : ℝ))] with j hj hle
  have hside : side (sides j₀) ≤ side (sides j) := by exact_mod_cast hle
  have hidx : sides j₀ ≤ sides j := by unfold side at hside; omega
  exact h4.of_marginal_le Subset.rfl (hc (sides j) hidx (T j) (T j₀) hj hQ).1

end QuarticField.SmearLimit
end
