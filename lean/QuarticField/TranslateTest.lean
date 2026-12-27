-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped Pointwise

/-- Translations with displacement in a compact set have a common
compact support, obtained by adding the two sets. -/
theorem translateTest_support (f : Test) {B : Set Space} {z : Space} (hz : z ∈ B) :
    translateTest z f ∈ regionTests (tsupport f + B) := by
  intro x hx
  have h : x + -z ∈ tsupport f :=
    tsupport_comp_subset_preimage (⇑f) (f := fun y => y + -z) (by fun_prop) hx
  exact Set.mem_add.mpr ⟨x + -z, h, z, hz, by abel⟩

/-- Each derivative translates pointwise. Its uniform modulus controls
the L² distance on the common compact support of nearby translates. -/
theorem continuous_jet_translation (f : Test) :
    Continuous (fun z : Space => jet (translateTest z f)) := by
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro z
  let B := Metric.closedBall z 1
  let K := tsupport f + B
  have hK : IsCompact K := f.hasCompactSupport.isCompact.add (isCompact_closedBall z 1)
  have hz : z ∈ B := Metric.mem_closedBall_self zero_le_one
  let χ : Lp ℝ 2 (volume : Measure Space) :=
    indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne (1 : ℝ)
  have hχ : ⇑χ =ᵐ[volume] K.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  let D (w : Space) := iteratedFDeriv ℝ j.val (translateTest w f)
  have hD (w : Space) : ⇑(jet (translateTest w f) j) =ᵐ[volume] D w := MemLp.coeFn_toLp _
  have off {w x : Space} (hw : w ∈ B) (hx : x ∉ K) : D w x = 0 :=
    Function.notMem_support.mp fun h =>
      hx (translateTest_support f hw (support_iteratedFDeriv_subset j.val h))
  have shift (w x : Space) : D w x = iteratedFDeriv ℝ j.val f (x + -w) :=
    iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ⇑f) j.val (-w) x
  have hu : UniformContinuous (iteratedFDeriv ℝ j.val f) :=
    (f.hasCompactSupport.iteratedFDeriv j.val).uniformContinuous_of_continuous
      (f.contDiff.continuous_iteratedFDeriv (by simp))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt hε ‖χ‖
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp hu η hη
  filter_upwards [Metric.closedBall_mem_nhds z one_pos, Metric.ball_mem_nhds z hδ]
    with w hw hwz
  rw [dist_eq_norm]
  rw [mul_comm] at hsmall
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hsmall
  filter_upwards [Lp.coeFn_sub (jet (translateTest w f) j) (jet (translateTest z f) j),
    hD w, hD z, hχ] with x hdiff h₁ h₂ hi
  rw [hdiff, Pi.sub_apply, h₁, h₂, hi]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, norm_one, mul_one, shift, shift, ← dist_eq_norm]
    apply le_of_lt
    apply hδ'
    rw [dist_add_left, dist_neg_neg]
    exact hwz
  · simp [hx, off hw hx, off hz hx]

/-- A locally H⁻³ field evaluates a translated smooth compactly supported
test continuously in its displacement. -/
theorem continuous_smear_translation (q : SobolevField) (f : Test) :
    Continuous (fun z : Space => q.val (translateTest z f)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hk := f.hasCompactSupport.isCompact.add (isCompact_closedBall z 1)
  obtain ⟨C, _, hC⟩ := q.property.2.2 _ hk
  have h := (tendsto_iff_dist_tendsto_zero.mp
    ((continuous_jet_translation f).tendsto z)).const_mul C
  rw [mul_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [Metric.closedBall_mem_nhds z one_pos] with w hw
  rw [Real.dist_eq]
  exact hC _ (translateTest_support f hw) _
    (translateTest_support f (Metric.mem_closedBall_self zero_le_one))

end QuarticField
end
