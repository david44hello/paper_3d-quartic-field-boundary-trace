-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ColdSecond
public import QuarticField.ColdProjection
public import QuarticField.WeightedPhases
public import QuarticField.TailInvariant
public import QuarticField.SmearLimit
public import QuarticField.CriticalSmear
public import QuarticField.Susceptibility

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace PhaseLimits
open Inputs Threshold SmearLimit

variable {p : Parameters} {T : ℕ → State} {Q : State} {σ : ℕ → ℕ} {K : Specification}

/-- The finite-side error vanishes at fixed separation. The Riemann sum
is taken on the original lattice, before identifying periodic sites. -/
theorem power (hz : ZhaoCriticalPairs p) (hσ : Tendsto σ atTop atTop) :
    FinitePower (fun j => latticePair p (refIndex (σ j))) := by
  intro f g hf hg
  obtain ⟨c,C,R,hc,hC,hR,hs⟩ := CriticalSmear.power_bounds hz
    (fun h hh => CriticalSmear.massBounds_of_tendsto hh (lattice_integral h)) hf hg
  refine ⟨c,C,R,hc,hC,hR,fun z hz ε he => ?_⟩
  have lim := (tendsto_const_nhds (x := C)).div_atTop (ref_tendsto.comp hσ)
  filter_upwards [hσ.eventually (hs z hz),lim.eventually (gt_mem_nhds he)] with j hj hj'
  filter_upwards [hj] with n hn
  change C / (side (refIndex (σ j)) : ℝ) < ε at hj'
  rw [CriticalSmear.pair_integral, Critical.periodic_eq] at hn
  unfold latticePair
  constructor <;> linarith only [hn.1,hn.2,hj']

theorem decay (h0 : p.field = 0) (hc : p.mass = criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (spin : PairInequalities) (bd : ReferencePair.Bound p) (hz : ZhaoCriticalPairs p)
    (hσ : Tendsto σ atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (refIndex (σ j)) (T j)) (ht : LocalWeak T Q)
    (chartMoments : ChartMoments p) (ho : ∀ f, Fourth T f) : CriticalDecay Q :=
  critical_decay_of_chart h0 hc hm spin bd (ref_tendsto.comp hσ) href ht chartMoments ho
    (power hz hσ)

/-- Cold second moment for every signed test of integral one. The
positive constant is chosen before the test, though the cutoffs in
side and mesh can depend on the test. -/
theorem cold_limit (h0 : p.field = 0) (hc : p.mass < criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (hz : ZhaoEstimates p) (hσ : Tendsto σ atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (refIndex (σ j)) (T j)) (ht : LocalWeak T Q)
    (chartMoments : ChartMoments p) (ho : ∀ f, Fourth T f) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Test, (∫ x, f x) = 1 → c ≤ ∫ X, X f ^ 2 ∂Q.toMeasure := by
  let τ := (criticalMass p - p.mass)/2
  obtain ⟨c,_,hc',hh⟩ := hz.hot_cold p.mass τ (by unfold τ; linarith)
  have ha := hm.eventually (lt_mem_nhds (show p.mass + τ < criticalMass p by unfold τ; linarith))
  refine ⟨c/4,by positivity,fun f hf => ?_⟩
  simp only [sq]
  apply ge_of_tendsto (mixed ht (ho f) (ho f)).2
  filter_upwards [hσ.eventually hh, href, chart_eventually (ref_tendsto.comp hσ) f]
    with j hj hr hf'
  have hf4 := fourth_of_chart h0 chartMoments hf'
  apply ge_of_tendsto (mixed hr.2 hf4 hf4).2
  filter_upwards [ha,hj,cold_second h0 f hf] with n hn hn' hh'
  simpa only [sq] using hh' (refIndex (σ j)) c hc' (hn'.2 hn.le)

/-- Take the minimal-norm element of the closed affine family of
integral-one smears. Translation and negated reflection preserve this
family. Weighting by the two parts of the minimizing variable gives
opposite means for every test. -/
theorem coexist (h0 : p.field = 0) (hc : p.mass < criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (hz : ZhaoEstimates p) (hσ : Tendsto σ atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (refIndex (σ j)) (T j)) (ht : LocalWeak T Q)
    (chartMoments : ChartMoments p) (ho : ∀ f, Fourth T f)
    (hd : DLR p K Q) (hi : Invariant Q) (hs : Q.map Neg.neg = Q) :
    ∃ P P', DLR p K P ∧ DLR p K P' ∧ P ≠ P' ∧ Invariant P ∧ Invariant P' ∧ Opposite P P' := by
  obtain ⟨c,hc',hl⟩ := cold_limit h0 hc hm hz hσ href ht chartMoments ho
  have hx (f : Test) : MemLp (fun X : Field => X f) 2 Q.toMeasure :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply f).aestronglyMeasurable).mpr
      (by simpa only [sq] using (mixed ht (ho f) (ho f)).1)
  obtain ⟨Y,hy,hpos,hshift,hodd,hpair⟩ := ColdProjection.exists_projection ht.1 hi hs hx hc' hl
  exact WeightedPhases.phases hd hi hs hy hx hshift
    (hi.aestronglyMeasurable_exterior hy.aestronglyMeasurable hshift) hodd hpair hpos

end PhaseLimits

end QuarticField
end
