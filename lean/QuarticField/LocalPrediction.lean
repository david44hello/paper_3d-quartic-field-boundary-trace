-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SelectApprox
public import QuarticField.ExtremeScreen

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open Prediction ExtremeScreen SoftOrder ExteriorTests
variable {p : Parameters} {D W : Set Space} {E : Domain} {s d : ℕ} {Q : State}
  {f : ℕ → Test} {F : Field → ℝ} {b : Bool} {R : ℕ}

theorem ordered_at (spin : Inputs.SpinInequalities) (p : Parameters) (b : Bool)
    (hf : IncreasingCylinder F) (hu : unit F)
    (supp : ∀ᶠ n in atTop, Supported n (ExtremeScreen.core D R n) F) :
    OrderedAt p D b F R (v p b D F R) := by
  intro a r ha hr ε he
  have hms : Measurable (signed b F) := by cases b <;> simp [signed,hu.1,hu.1.neg]
  have hm n : Measurable (v p b D F R n) := predict_meas p b n R _ hu.1
  constructor
  · intro H hh
    filter_upwards [ExtremeScreen.upper spin p b D hf hu supp he ha hr H hh] with i hi
    exact (paired_pull p b (a i) (r i) hms hh.basic.1).symm.trans_le
      (hi.trans_eq (congrArg (· + ε/2) (paired_pull p b (a i) (r i) (hm _) hh.basic.1)))
  · filter_upwards [ExtremeScreen.mean spin p b D hf hu supp he ha hr] with i hi
    exact (pull_int p b (a i) (r i) _ (hm _)).symm.trans_le hi

/-- Local patch estimate solely for the explicit finite expectation.
The test family is fixed before choosing the ramp or the precision.
Only sufficiently large dyadic tori are used. -/
def LocalEstimates (p : Parameters) : Prop :=
  ∀ b : Bool, ∀ D : Set Space, Regular D → ∃ f : ℕ → Test, (∀ S, DenseOnSurface S f) ∧
    ∀ (l : ℕ) (u : Fin l → Test) (t : Fin l → ℝ), (∀ i, Orthants.Positive D (u i)) →
      ∀ k : ℕ, ∀ᶠ R in atTop,
        ∃ E : Domain, ∀ᶠ j in atTop, Varying p D E (Threshold.refIndex j) f
          (v p b D (Ramp.cylinder u t k) R)

theorem local_meas (p : Parameters) (b : Bool) (D : Set Space) (R : ℕ)
    (hR : 0 < R) (hf : Measurable F) (ho : IsOpen W)
    (hw : Metric.closedBall 0 (R : ℝ) ⊆ W) :
    ∀ᶠ n in atTop, Measurable[regionSigma W] (v p b D F R n) := by
  filter_upwards [CommonTrace.inside (isCompact_closedBall _ _) ho hw] with n hn
  let B := ExtremeScreen.core D R n
  have hm : Measurable[regionSigma W] (localPins b n R B) := by
    let : MeasurableSpace Field := regionSigma W
    have obs : Measurable (observe W) := Measurable.of_comap_le le_rfl
    refine Measurable.of_eval fun j => ?_
    by_cases h : j.val ∈ cube n R
    · have hj := hn j.val (Metric.ball_subset_closedBall
        (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (mem_cube hR _).mp h)))
      simp only [localPins,ite_eq_left h]
      exact ((measurable_pi_apply (⟨RecoverSpin.spinTest n j.val,hj⟩ : ↥(regionTests W))).comp
        obs).div_const _
    · simp only [localPins,ite_eq_right h]
      exact measurable_const
  have hg : Measurable (signed b F) := by cases b <;> simp [signed,hf,hf.neg]
  exact (MixIntegral.mean_measurable p n B (hg.comp (measurable_boxField n B))).comp hm

theorem finite_localization (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (loc : LocalEstimates p) : FiniteLocalization p := by
  intro b D hd
  obtain ⟨f,dense,hf⟩ := loc b D hd
  refine ⟨f,dense,fun l u t hu k => ?_⟩
  filter_upwards [hf l u t hu k,ramp_eventually hd hu t k,eventually_gt_atTop 0]
    with R hR supp pos
  obtain ⟨E,est⟩ := hR
  obtain ⟨r,hbound⟩ := E.property.2.closure.subset_closedBall (0 : Space)
  let M := max r (R : ℝ) + 1
  let K := Metric.closedBall (0 : Space) M
  let W := Metric.ball (0 : Space) M
  have hk : IsCompact K := isCompact_closedBall _ _
  have hf' : unit (Ramp.cylinder u t k) := (Test01.ramp hu t k).basic
  have h₁ : closure E.val ⊆ W :=
    hbound.trans (Metric.closedBall_subset_ball
      ((le_max_left _ _).trans_lt (lt_add_one _)))
  have h₂ : Metric.closedBall (0 : Space) (R : ℝ) ⊆ W :=
    Metric.closedBall_subset_ball ((le_max_right _ _).trans_lt (lt_add_one _))
  have h₃ := frontier_subset_closure.trans h₁
  have room : frontier E.val ⊆ interior K := h₃.trans Metric.ball_subset_interior_closedBall
  obtain ⟨j,hj,⟨Q,_,hq,_,_⟩,hs⟩ := (est.and
    ((ReferencePair.reference_tilt h.bound h.chart h.modes).and
      (Threshold.ref_tendsto.eventually (eventually_gt_atTop (4*M))))).exists
  let s := Threshold.refIndex j
  have hM : 0 < M := by unfold M; positivity
  have hK : K ⊆ chart s := Metric.closedBall_subset_ball (by unfold s; linarith)
  have het : Encloses W s := ⟨0,Metric.closure_ball_subset_closedBall.trans hK⟩
  have he : Encloses E.val s := ⟨0,h₁.trans (Metric.ball_subset_closedBall.trans hK)⟩
  have small (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist x y < (side s:ℝ)/2 := by
    unfold s
    linarith only [hs,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,
      dist_triangle_right x y (0:Space)]
  have hm := local_meas p b D R pos hf'.1 Metric.isOpen_ball h₂
  have hb (n) (X) : |v p b D (Ramp.cylinder u t k) R n X| ≤ 1 := predict_bound p b n R _ hf' X
  exact ⟨E,s,Q,K,W,_,hk,hK,room,small,hq,Metric.isOpen_ball,h₃,het,
    hm.mono (fun n hn => ⟨hn,hb n⟩),
    ordered_at h.spin p b (Ramp.admissible_cylinder (fun i => (hu i).2) t k) hf' supp,
    patch_approx h heat (dense _) hk hK room small hq he
      (hm.mono fun n hn => ⟨hn.mono (regionSigma_le _) le_rfl,hb n⟩) hj⟩

end GridPatch

open Inputs
theorem from_patch_estimates (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (loc : ∀ p, GridPatch.LocalEstimates p) : MainResults :=
  from_local_predictions inputs ghs hm heat src
    (fun p => GridPatch.finite_localization (inputs p) heat (loc p))

end QuarticField
end
