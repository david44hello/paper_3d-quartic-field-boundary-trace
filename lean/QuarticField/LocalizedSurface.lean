-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalLists
public import QuarticField.CoreSensitivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open GridSurface PinGradient CorePatch Threshold
variable {p : Parameters} {D : Set Space} {E : Domain} {s R d : ℕ}
  {f : ℕ → Test} {F : Field → ℝ} {b : Bool} {v : ℕ → Field → ℝ}

theorem empty_estimate (p : Parameters) (b : Bool) (ag : Agrees D E R)
    (he : frontier E.val = ∅) (hf : Prediction.unit F) :
    ∀ᶠ n in atTop, Sensitive E s R 0 n (ExtremeScreen.v p b D F R n) := by
  refine Eventually.of_forall fun n => ?_
  have hB : ExtremeScreen.core D R n = ∅ := by
    rw [ag.core_eq]
    ext i
    simp only [ExtremeScreen.mem_core,Prediction.empty_of_frontier_empty he,mem_empty_iff_false,
      false_and,and_false,Finset.notMem_empty]
  have empty : IsEmpty ↥(exteriorSites (ExtremeScreen.core D R n)) := by
    constructor
    rintro ⟨i,hi⟩
    obtain ⟨x,hx,_⟩ := TorusChart.exterior_neighbor hi
    rw [hB] at hx
    exact Finset.notMem_empty _ hx
  refine ⟨fun _ => ExtremeScreen.v p b D F R n 0,
    fun _ => ExtremeScreen.predict_bound _ _ _ _ _ hf _,?_,?_⟩
  · intro y i t
    simp [FixedPinsResponse.pinCost]
  · intro φ
    unfold ExtremeScreen.v ExtremeScreen.predict
    have hpin : ExtremeScreen.localPins b n R (ExtremeScreen.core D R n) (torusField n s φ) =
        ExtremeScreen.localPins b n R (ExtremeScreen.core D R n) 0 := by
      ext i
      exact isEmptyElim i
    rw [hpin]

theorem sensitive (h : PhaseInputs p) (src : NetRisk.Estimates)
    (b : Bool) (ag : Agrees D E R) (hR : 0 < R)
    (hne : (frontier E.val).Nonempty) (u : Fin d → Test) (t : Fin d → ℝ) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Sensitive E (refIndex j) R C n
      (ExtremeScreen.v p b D (Ramp.cylinder u t k) R n) := by
  obtain ⟨r,hr⟩ := E.property.2.closure.subset_closedBall (0 : Space)
  obtain ⟨δ,H,hδ,hH,tube⟩ := src.tubes E hne
  filter_upwards [ref_tendsto.eventually (eventually_gt_atTop (8*(r+1))),
    ref_tendsto.eventually (eventually_gt_atTop (8*((R:ℝ)+6)))] with j hj hlarge
  let s := refIndex j
  have hside : 8*(R+6) < side s := by exact_mod_cast hlarge
  have hs : closure E.val ⊆ chart s := hr.trans (Metric.closedBall_subset_ball (by
    unfold s; linarith [(Nat.cast_nonneg (side (refIndex j)) : (0:ℝ) ≤ _)]))
  obtain ⟨c,L,U,hc,_,hU,geom⟩ := Surface.grid_collar h.pair src.skel h.add
    (h.gaussian p.mass) (h.small p.mass) h.dir h.chart E.property hne
    (frontier_subset_closure.trans hr) hj hδ hH tube
  obtain ⟨C,hC,est⟩ := CoreSensitivity.ramp_bridge h.spin h.pair h.add p b R s c L U
    hc hU.le u t k
  refine ⟨C,hC,?_⟩
  filter_upwards [geom,ag.core_zero hs hside,ag.local_pin hs hside] with n hn hz hp
  exact est n (ExtremeScreen.core D R n) _ _ hz hp (ExtremeScreen.core_subset D R n)
    (PinInterval.fits n hR (by omega)) hn.1 hn.2.2

/-- Complete each bounded patch, then include every list required at a
countable precision and resolution in one dense trace family. The finite
comparison itself uses only the original uncompleted open set. -/
theorem of_averages (h : PhaseInputs p) (src : NetRisk.Estimates)
    (localize : LocalAverages p) : LocalEstimates p := by
  intro b D hd
  choose E hE using fun R : ℕ =>
    RoundDomain.exists_domain hd (show 0 < (R:ℝ)+6 by positivity)
  obtain ⟨f,dense,lists⟩ := choose_lists localize E
  refine ⟨f,dense,?_⟩
  intro l u t hu k
  filter_upwards [eventually_gt_atTop 0] with R hR
  have ag : Agrees D (E R) R := agrees_of_inter (hE R).symm
  refine ⟨E R,?_⟩
  rcases (frontier (E R).val).eq_empty_or_nonempty with hem|hne
  · exact Eventually.of_forall fun j => varying_empty p D f hem
      (empty_estimate p b ag hem (ExteriorTests.Test01.ramp hu t k).basic)
  filter_upwards [sensitive h src b ag hR hne u t k,lists R hR hne] with j hsen hl
  obtain ⟨C,hC,hv⟩ := hsen
  exact varying_of_lists ag hl hC hv

end GridPatch

open Inputs
/-- Reduction of Theorem 9.1 to approximation of local functions of
surface pins. No assertion about a continuum state is in LocalAverages. -/
theorem from_local_averages (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (loc : ∀ p, GridPatch.LocalAverages p) : MainResults :=
  from_patch_estimates inputs ghs hm heat src (fun p => GridPatch.of_averages (inputs p) src (loc p))

end QuarticField
end
