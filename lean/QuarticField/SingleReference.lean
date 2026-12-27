-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FinitePrediction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open Threshold

/-- The remaining bounded-domain estimate. At arbitrarily fine reference
scales one countable family of smooth tests permits finite prediction.
The choice may depend on the side, and the list can grow with accuracy. -/
def SurfacePrediction (p : Parameters) : Prop :=
  ∀ D : Domain, ∀ᶠ j in atTop, ∃ f : ℕ → Test,
    DenseOnSurface (frontier D.val) f ∧ FiniteEstimates p D (refIndex j) f

/-- Choose one reference side with room for sampling and simultaneous
finite prediction, for a given bounded domain. -/
theorem reference_data {p : Parameters} (h : PhaseInputs p)
    (est : SurfacePrediction p) (D : Domain) :
    ∃ (s : ℕ) (K : Set Space) (Q T : State) (f : ℕ → Test),
      IsCompact K ∧ K ⊆ chart s ∧ frontier D.val ⊆ interior K ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2) ∧ Encloses D.val s ∧
      Reference (FieldTilt.zero p) s Q ∧ Reference p s T ∧ T.toMeasure ≪ Q.toMeasure ∧
      DenseOnSurface (frontier D.val) f ∧ FiniteEstimates p D s f := by
  obtain ⟨r,hr⟩ := D.property.2.closure.subset_closedBall (0 : Space)
  obtain ⟨j,⟨Q,T,hq,ht,he⟩,⟨f,hf,hest⟩,hs⟩ := ((ReferencePair.reference_tilt
    h.bound h.chart h.modes).and ((est D).and
      (ref_tendsto.eventually (eventually_gt_atTop (4*(r+1)))))).exists
  let K := Metric.closedBall (0 : Space) (r+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have halo := hr.trans (Metric.closedBall_subset_ball (lt_add_one r))
  have hw : frontier D.val ⊆ interior K :=
    frontier_subset_closure.trans (halo.trans Metric.ball_subset_interior_closedBall)
  have hc : K ⊆ chart (refIndex j) :=
    Metric.closedBall_subset_ball (by linarith)
  have enc : Encloses D.val (refIndex j) :=
    ⟨0,halo.trans (Metric.ball_subset_closedBall.trans hc)⟩
  have small (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      dist x y < (side (refIndex j):ℝ)/2 := by
    linarith only [hs,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,
      dist_triangle_right x y (0:Space)]
  have hac : T.toMeasure ≪ Q.toMeasure := by rw [he]; exact tilted_absolutelyContinuous _ _
  exact ⟨refIndex j,K,Q,T,f,hk,hc,hw,small,enc,hq,ht,hac,hf,hest⟩

theorem interior_laws {p : Parameters} (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (est : SurfacePrediction p) : InteriorLaws p := by
  refine ⟨0,fun D => ?_⟩
  obtain ⟨s,K,Q,T,f,hk,hc,hw,small,enc,hq,ht,hac,hf,hest⟩ := reference_data h est D
  exact from_finite h heat hk hc hw small enc hq ht hac hf hest

end Prediction

open Inputs

theorem from_finite_predictions (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate)
    (estimate : ∀ p, Prediction.SurfacePrediction p)
    (localize : ∀ p K, CommonLaws p K → SoftOrder.LocalizedTests p K) : MainResults := by
  intro p
  have h := inputs p
  obtain ⟨K,hK⟩ := h.specification (Prediction.interior_laws h heat (estimate p))
  exact ⟨K,h.bounded_of_common (ghs p) (hm p) hK,h.phase_of_common hK,
    h.unbounded_of_common hK (localize p K hK)⟩

end QuarticField
end
