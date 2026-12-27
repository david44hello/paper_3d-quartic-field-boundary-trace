-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MarkedMarginal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Comparison
open Split LatticeGibbs.Quartic

variable {I : Type} [Fintype I]

theorem range_compact (I : Type) [Fintype I] (a : ℝ) : IsCompact (rangeSet I a) := by
  have eq : rangeSet I a = Icc (fun _ : I => -(1/a)) (fun _ => 1/a) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => (abs_le.mp (hx i (Finset.mem_univ _))).1,
        fun i => (abs_le.mp (hx i (Finset.mem_univ _))).2⟩
    · exact fun hx i _ => abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  rw [eq]
  exact isCompact_Icc

theorem range_volume_pos (I : Type) [Fintype I] {a : ℝ} (ha : 0 < a) :
    0 < volume (rangeSet I a) := by
  have ht : 0 < 1/a := one_div_pos.mpr ha
  refine (Metric.isOpen_ball.measure_pos volume
    ((Metric.nonempty_ball (x := (0 : I → ℝ))).mpr ht)).trans_le (measure_mono ?_)
  intro x hx i _
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm x i).trans hx.le)

/-- On a positive-width cube the integral is strictly positive for
arbitrary coefficients, including vanishing or negative quartic terms. -/
theorem cutZ_pos (J : I → I → ℝ) (h r l : I → ℝ) {a : ℝ} (ha : 0 < a) :
    0 < cutZ J h r l a := by
  have hi : IntegrableOn (weight J h r l) (rangeSet I a) :=
    (continuous_weight J h r l).continuousOn.integrableOn_compact (range_compact I a)
  have hs : Function.support (weight J h r l) = univ :=
    eq_univ_of_forall fun x => (weight_pos J h r l x).ne'
  unfold cutZ
  refine (integral_pos_iff_support_of_nonneg (fun x => (weight_pos J h r l x).le) hi).2 ?_
  rw [hs, Measure.restrict_apply_univ]
  exact range_volume_pos I ha

/-- Compactness of the fixed cut cube gives continuity in the source
without any growth hypotheses on the uncut weight. -/
theorem cutZ_continuous (J : I → I → ℝ) (r l : I → ℝ) (a : ℝ) :
    Continuous (fun h => cutZ J h r l a) := by
  refine continuous_parametric_integral_of_continuous
    (f := fun h => weight J h r l) ?_ (range_compact I a)
  unfold Function.uncurry weight logWeight
  fun_prop

variable (A : I → Prop) [DecidablePred A]

theorem source_continuous_joint (J : I → I → ℝ) :
    Continuous (fun z : (I → ℝ) × (Out A → ℝ) => source A J z.1 z.2) := by
  unfold source
  fun_prop

theorem outside_continuous_joint (J : I → I → ℝ) (r l : I → ℝ) :
    Continuous (fun z : (I → ℝ) × (Out A → ℝ) => outside A J z.1 r l z.2) := by
  unfold outside weight logWeight right
  fun_prop

/-- Both the field and the retained spins can vary, including at
boundary points of the admissible cube. -/
theorem fibre_continuous_joint (J : I → I → ℝ) (r l : I → ℝ) (a : ℝ) :
    Continuous (fun z : (I → ℝ) × (Out A → ℝ) => fibre A J z.1 r l a z.2) :=
  ((cutZ_continuous (Jl A J) (left A r) (left A l) a).comp
    (source_continuous_joint A J)).mul (outside_continuous_joint A J r l)

theorem fibre_continuous (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) :
    Continuous (fibre A J h r l a) := by
  have hc : Continuous (fun y : Out A → ℝ => (h, y)) := continuous_const.prodMk continuous_id
  have ht := (fibre_continuous_joint A J r l a).comp hc
  simpa only [Function.comp_def] using ht

theorem fibre_pos (J : I → I → ℝ) (h r l : I → ℝ) {a : ℝ} (ha : 0 < a) (y : Out A → ℝ) :
    0 < fibre A J h r l a y :=
  mul_pos (cutZ_pos (Jl A J) (source A J h y) (left A r) (left A l) ha)
    (weight_pos (Jr A J) (right A h) (right A r) (right A l) y)

variable (L : In A → Prop) [DecidablePred L]

/-- The normalized expression for two successive splits is continuous
in both marked configurations. On the closed cube there is no need
to multiply by either cut indicator. -/
theorem marked_fibre_continuous (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) :
    Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) =>
      fibre L (Jl A J) (source A J h z.2) (left A r) (left A l) a z.1 *
        outside A J h r l z.2 / cutZ J h r l a) := by
  have hc : Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) => (h, z.2)) :=
    continuous_const.prodMk continuous_snd
  have hs : Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) =>
      (source A J h z.2, z.1)) :=
    ((source_continuous_joint A J).comp hc).prodMk continuous_fst
  exact (((fibre_continuous_joint L (Jl A J) (left A r) (left A l) a).comp hs).mul
    ((outside_continuous_joint A J r l).comp hc)).div_const _

theorem marked_fibre_pos (J : I → I → ℝ) (h r l : I → ℝ) {a : ℝ} (ha : 0 < a)
    (x : Out L → ℝ) (y : Out A → ℝ) :
    0 < fibre L (Jl A J) (source A J h y) (left A r) (left A l) a x *
      outside A J h r l y / cutZ J h r l a :=
  div_pos (mul_pos (fibre_pos L (Jl A J) (source A J h y) (left A r) (left A l) ha x)
    (weight_pos (Jr A J) (right A h) (right A r) (right A l) y)) (cutZ_pos J h r l ha)

end QuarticField.Comparison
end
