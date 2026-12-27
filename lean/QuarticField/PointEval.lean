-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.JetPatch

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open scoped Classical Topology ContDiff ENNReal
namespace QuarticField.Patch

theorem eval_local (x : Space) : LocallyHMinus3 (fun f => f x) := by
  apply Evaluation.Atomic.local
  intro K _
  exact ⟨Unit,inferInstance,fun _ => x,fun _ => 1,fun f _ => by simp⟩

/-- Evaluation at x as a bounded functional on the jet image. -/
def pointEval (d : ℕ) (x : Space) : Dual d :=
  read d ⟨fun f => f x,eval_local x⟩

@[simp] theorem pointEval_entry (d : ℕ) (x : Space) (f : ↥(tests d)) :
    pointEval d x (entry d f) = f.val x := read_entry _ _ _

private theorem line_difference (f : Test) (x : Space) (i : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    ‖f (update x i b) - f (update x i a)‖ₑ ≤
      ∫⁻ t in Ioc a b, ‖iteratedFDeriv ℝ 1 f (update x i t)‖ₑ := by
  have hf : ContDiff ℝ 1 f := f.contDiff.of_le (by simp)
  have hd : ContDiff ℝ 1 (f ∘ update x i) := hf.comp (by convert contDiff_update 1 x i)
  have ht := intervalIntegral.integral_deriv_eq_sub (a := a) (b := b) (f := f ∘ update x i)
    (fun _ _ => (hd.differentiable one_ne_zero).differentiableAt)
    ((hd.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab] at ht
  simp only [Function.comp_apply] at ht
  rw [← ht]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [fderiv_comp_deriv _ (hf.differentiable one_ne_zero).differentiableAt
    (hasDerivAt_update x i t).differentiableAt]
  have he : ‖iteratedFDeriv ℝ 1 f (update x i t)‖ₑ = ‖fderiv ℝ f (update x i t)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
  rw [he]
  exact (ContinuousLinearMap.le_opENorm _ _).trans (by simp [deriv_update, Pi.eNorm_single])

/-- Restrict only the coordinate used for the finite difference.
The other two coordinates range over the support box. -/
private def slab (d : ℕ) (i : Fin 3) (a b : ℝ) : Set Space :=
  Icc (update (fun _ => -(d : ℝ)) i a) (update (fun _ => (d : ℝ)) i b)

private theorem mem_slab {d : ℕ} {i : Fin 3} {a b : ℝ} {x : Space}
    (hx : ‖x‖ ≤ (d : ℝ)) (hi : x i ∈ Ioc a b) : x ∈ slab d i a b := by
  have h (j : Fin 3) : -(d : ℝ) ≤ x j ∧ x j ≤ (d : ℝ) := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm x j).trans hx
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hi.1.le
    · rw [update_of_ne hj]; exact (h j).1
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hi.2
    · rw [update_of_ne hj]; exact (h j).2

private theorem slab_cost (d : ℕ) (i : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    Evaluation.cost (slab d i a b) = 2 * d * Real.sqrt (b-a) := by
  have h : update (fun _ => -(d : ℝ)) i a ≤ update (fun _ => (d : ℝ)) i b := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using hab
    · rw [update_of_ne hj, update_of_ne hj]; exact neg_le_self (by positivity)
  have hv : (volume (slab d i a b)).toReal = (2 * (d : ℝ))^2 * (b-a) := by
    rw [slab, Real.volume_Icc_pi_toReal h, Fin.prod_univ_three]
    fin_cases i <;> simp <;> ring_nf
    simp
  rw [Evaluation.cost, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, hv,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Integrate the first derivative on the short interval and the next two
derivatives over their entire axes. Off the support box the third derivative vanishes. -/
private theorem slab_l1 {d : ℕ} {f : Test}
    (hf : f ∈ regionTests (Metric.closedBall 0 (d : ℝ))) (x : Space) (i : Fin 3)
    {a b : ℝ} (hab : a ≤ b) :
    ‖f (update x i b) - f (update x i a)‖ₑ ≤
      eLpNorm (iteratedFDeriv ℝ 3 f) 1 (volume.restrict (slab d i a b)) := by
  have axes : ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (Finset.univ : Finset (Fin 3)) = {i,j,k} := by decide
  obtain ⟨j,k,hij,hik,hjk,hall⟩ := axes i
  let K := slab d i a b
  let g := iteratedFDeriv ℝ 3 f
  have hk : MeasurableSet K := measurableSet_Icc
  have hg : Continuous g := f.contDiff.continuous_iteratedFDeriv (by simp)
  have hm : Measurable (K.indicator (fun y => ‖g y‖ₑ)) := hg.eNorm.measurable.indicator hk
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, ← lintegral_indicator hk,
    volume_pi, lintegral_eq_lmarginal_univ x, hall,
    lmarginal_insert _ hm (by simp [hij,hik])]
  refine (line_difference f x i hab).trans ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Ioc a b
  case neg => rw [indicator_of_notMem ht]; exact bot_le
  rw [indicator_of_mem ht, lmarginal_insert _ hm (by simp [hjk])]
  refine (Evaluation.slice_deriv f.contDiff f.hasCompactSupport 1 (update x i t) j).trans
    (lintegral_mono fun v => ?_)
  rw [lmarginal_singleton]
  refine (Evaluation.slice_deriv f.contDiff f.hasCompactSupport 2 (update (update x i t) j v) k).trans
    (lintegral_mono fun w => ?_)
  let q := update (update (update x i t) j v) k w
  change ‖g q‖ₑ ≤ K.indicator (fun y => ‖g y‖ₑ) q
  by_cases hq : g q = 0
  · rw [hq, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]; exact bot_le
  have hs : q ∈ Metric.closedBall (0 : Space) (d : ℝ) :=
    hf (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := ⇑f) 3 hq)
  rw [Metric.mem_closedBall, dist_zero_right] at hs
  have hmem : q ∈ K := mem_slab hs (by simpa only [q,update_of_ne hik,update_of_ne hij,
    update_self] using ht)
  rw [indicator_of_mem hmem]

private theorem slab_bound {d : ℕ} {f : Test}
    (hf : f ∈ regionTests (Metric.closedBall 0 (d : ℝ))) (x : Space) (i : Fin 3)
    {a b : ℝ} (hab : a ≤ b) :
    |f (update x i b) - f (update x i a)| ≤ 2 * d * Real.sqrt (b-a) * sobolev3 f := by
  let g := iteratedFDeriv ℝ 3 f
  let K := slab d i a b
  have hg : Continuous g := f.contDiff.continuous_iteratedFDeriv (by simp)
  have h2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport (f.hasCompactSupport.iteratedFDeriv 3)
  have ht := (slab_l1 hf x i hab).trans
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num) hg.aestronglyMeasurable)
  norm_num [Measure.restrict_apply_univ] at ht
  have hm := ht.trans (mul_le_mul_of_nonneg_right
    (eLpNorm_mono_measure (p := 2) g Measure.restrict_le_self) (by positivity))
  have hb : volume K ≠ ⊤ := (show IsCompact K from isCompact_Icc).measure_lt_top.ne
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top h2.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb)) hm
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, mul_comm] at hh
  rw [← slab_cost d i hab]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Evaluation.cost_nn K))
  have he : ⇑(jet f 3) =ᵐ[volume] g := MemLp.coeFn_toLp _
  rw [← eLpNorm_congr_ae he, ← Lp.norm_def]
  exact norm_le_pi_norm _ 3

/-- An axis-parallel displacement costs the square root of its length
times the square root of the area of the support box in the other two axes. -/
theorem dist_pointEval_update_le (d : ℕ) (x : Space) (i : Fin 3) (a b : ℝ) :
    dist (pointEval d (update x i a)) (pointEval d (update x i b)) ≤
      2 * d * Real.sqrt (dist a b) := by
  have h (u v : ℝ) (huv : u ≤ v) :
      dist (pointEval d (update x i v)) (pointEval d (update x i u)) ≤
        2 * d * Real.sqrt (dist v u) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv), dual_dist,
      dual_norm_le_iff d _ (by positivity)]
    intro f hnorm
    change |pointEval d (update x i v) (entry d f) -
      pointEval d (update x i u) (entry d f)| ≤ _
    rw [pointEval_entry,pointEval_entry]
    exact (slab_bound (mem_tests.mp f.property) x i huv).trans
      (mul_le_of_le_one_right (by positivity) hnorm)
  rcases le_total a b with hab | hba
  · rw [dist_comm, dist_comm a b]
    exact h a b hab
  · exact h b a hba

/-- Telescope in the three coordinates. The support radius alone controls
the modulus of continuity uniformly on the unit ball of the jet image. -/
theorem dist_pointEval_le (d : ℕ) (x y : Space) :
    dist (pointEval d x) (pointEval d y) ≤ 6 * d * Real.sqrt (dist x y) := by
  let u := update x 0 (y 0)
  let v := update u 1 (y 1)
  have step (z : Space) (i : Fin 3) (hi : z i = x i) :
      dist (pointEval d z) (pointEval d (update z i (y i))) ≤
        2 * d * Real.sqrt (dist x y) := by
    have h := dist_pointEval_update_le d z i (z i) (y i)
    rw [update_eq_self, hi] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dist_le_pi_dist x y i))
      (by positivity))
  have h0 := step x 0 rfl
  have h1 := step u 1 (by simp [u])
  have h2 := step v 2 (by simp [v,u])
  have he : update v 2 (y 2) = y := by
    funext i
    fin_cases i <;> simp [v,u]
  rw [he] at h2
  refine (dist_triangle _ (pointEval d u) _).trans ?_
  refine (add_le_add h0 ((dist_triangle _ (pointEval d v) _).trans
    (add_le_add h1 h2))).trans_eq ?_
  ring

theorem continuous_pointEval (d : ℕ) : Continuous (pointEval d) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun y => dist_pointEval_le d y x)
      (by simpa using ht.sqrt.const_mul (6 * (d : ℝ))))

theorem pointEval_eq_zero {d : ℕ} {x : Space} (hx : x ∉ Metric.closedBall 0 (d : ℝ)) :
    pointEval d x = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨f,rfl⟩ := entry_surjective d y
  rw [pointEval_entry]
  change f.val x = 0
  exact by_contra fun h => hx ((mem_tests.mp f.property) (subset_tsupport _ h))

theorem hasCompactSupport_pointEval (d : ℕ) : HasCompactSupport (pointEval d) := by
  refine (isCompact_closedBall (0 : Space) (d : ℝ)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
  exact fun x hx => by_contra fun h => hx (pointEval_eq_zero h)

end QuarticField.Patch
end
