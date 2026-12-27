-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Exhaustion
public import QuarticField.Convexity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Patch
open TopologicalSpace TightComparison
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000

variable {p : Parameters} {K : Specification} {P : ℕ → State} {Q : State}

/-- Local tightness also holds before the continuum limit on expanding
tori. Both mesh and volume can be taken along arbitrary sequences. -/
theorem growing_tori (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) {n s : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hs : Tendsto s atTop atTop) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      LocalWeak (fun j => torusState p (n (σ j)) (s (σ j))) Q := by
  let P := fun j => torusState p (n j) (s j)
  refine subseq (P := P) (fun j => Evaluation.torus_law _ _ _) ?_
  intro d
  obtain ⟨k, ⟨S,hS⟩,hk⟩ := (refs.and (Threshold.ref_tendsto.eventually
    (eventually_gt_atTop (2 * ((d : ℝ) + 1))))).exists
  obtain ⟨C,hC,hpair⟩ := Recenter.paired_tori spin fixed (encloses_region d hk)
  refine of_paired (P := P) (hS.2.subseq hn) hC ?_ (reader d) (reader_meas d) (reader_limit d)
  intro δ hd
  filter_upwards [hn.eventually (hpair δ hd),hs.eventually
    (eventually_ge_atTop (Threshold.refIndex k))] with j hj hj'
  exact hj (s j) hj'

theorem tight_boxes (den : UniformDensities p) (refs : References p)
    (hp : ∀ j, BoxLimit p (P j)) : Tight P := by
  intro d
  obtain ⟨k,⟨S,hS⟩,hk⟩ := (refs.and (Threshold.ref_tendsto.eventually
    (eventually_gt_atTop (2 * ((d : ℝ) + 1))))).exists
  obtain ⟨C,_,hc⟩ := den _ Metric.isOpen_ball Metric.isBounded_ball _ _
    (encloses_region d hk) hS
  exact of_domination (P := P) (Eventually.of_forall fun j => (hc _ (hp j)).1)
    (reader d) (reader_meas d)

/-- Interval constraints are closed because every objective used to
separate the finite expectation vectors is a bounded continuous test. -/
theorem closed_intervals (h : ∀ j, Mesh.AllIntervals p (P j)) (hw : LocalWeak P Q) :
    Mesh.AllIntervals p Q := by
  intro R hR D hD g hg M hM F hf hl he c δ hd hpin
  apply le_of_tendsto ((hw.2.2 F hf).sub_const c).abs
  exact Eventually.of_forall fun j => h j hR D hD hg hM hf hl he c δ hd hpin

theorem gibbs_compact (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) : GibbsCompact p K := by
  intro P hp
  have tight := mixture_compact spin fixed common.references
  have den := uniform_densities spin fixed
  have hbox (j) := Mesh.converse spin fixed common tight (hp j)
  obtain ⟨Q,σ,hσ,hw⟩ := subseq (fun j => (hp j).1.1) (tight_boxes den common.references hbox)
  have hi (j) : Mesh.AllIntervals p ((P ∘ σ) j) := by
    intro R hR D hD g hg M hM F hf hl he
    exact Mesh.state_envelope spin common den tight.box.exists_limit (hp (σ j))
      hR D hD hg hM hf hl he
  have hq := tight.box_limit hw.1 (Mesh.AllIntervals.approx (closed_intervals hi hw))
  exact ⟨Q,hq.dlr den common,σ,hσ,hw⟩

end Patch

end QuarticField
end
