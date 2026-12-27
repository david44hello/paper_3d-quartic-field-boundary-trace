-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal ContDiff
namespace QuarticField.GridSurface
open SmoothSide SharpEnergy

variable {S : Set Space} {b : Space → ℝ} {B : ℝ} {f : ℕ → Test}

/-- A smooth average of surface values near x. The extra weight r at
value zero keeps the denominator positive away from the surface. -/
private theorem smooth_average (hS : IsCompact S) (hne : S.Nonempty)
    (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B) {r : ℝ} (hr : 0 < r) :
    ∃ g : Test, (∀ x, |g x| ≤ B) ∧ ∀ x ∈ S, ∀ η : ℝ, 0 ≤ η →
      (∀ y ∈ S, dist y x < 2*r → |b y - b x| ≤ η) → |g x - b x| ≤ η + r*B := by
  obtain ⟨e,N,J,he,hN,hJ⟩ := labels hS hne hr
  let t := Finset.range (N+1)
  let w := fun i => bump (e i) (2*r) (by positivity)
  let v := fun x => ∑ i ∈ t, w i x * b (e i)
  let m := fun x => ∑ i ∈ t, w i x
  let q := fun x => m x + r
  have hm (x) : 0 ≤ m x := Finset.sum_nonneg fun i _ => (w i).nonneg
  have hq (x) : 0 < q x := add_pos_of_nonneg_of_pos (hm x) hr
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v :=
    ContDiff.sum fun i _ => (w i).contDiff.mul contDiff_const
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q :=
    (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m from
      ContDiff.sum fun i _ => (w i).contDiff).add contDiff_const
  have hc : HasCompactSupport (v / q) := by
    apply (t.isCompact_biUnion fun i _ => isCompact_closedBall (e i) (2*r)).of_isClosed_subset
      (isClosed_tsupport _)
    refine closure_minimal (fun x hx => ?_)
      (isClosed_biUnion_finset fun i _ => Metric.isClosed_closedBall)
    have hx' : v x ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨i,hi,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    refine mem_iUnion₂.mpr ⟨i,hi,Metric.mem_closedBall.mpr (le_of_not_gt fun h => ?_)⟩
    exact hh (by rw [(w i).zero_of_le_dist h.le,zero_mul])
  let g : Test := ⟨v / q, hv.div hd (fun x => (hq x).ne'), hc, fun _ _ => trivial⟩
  have hg (x) : g x = v x / q x := rfl
  refine ⟨g,fun x => ?_,fun x hx η hη hosc => ?_⟩
  · rw [hg,abs_div,abs_of_pos (hq x),div_le_iff₀ (hq x),mul_comm B]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show m x ≤ q x from
      le_add_of_nonneg_right hr.le) hB)
    rw [show m x = ∑ i ∈ t, w i x from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (w i).nonneg]
    exact mul_le_mul_of_nonneg_left (hb _ (he i)) (w i).nonneg
  · have h1 : 1 ≤ m x := by
      have hw : w (J x) x = 1 := (w (J x)).one_of_mem_closedBall
        (Metric.mem_closedBall.mpr (show dist x (e (J x)) ≤ 2*r/2 by
          linarith only [hJ x hx]))
      exact hw.ge.trans (Finset.single_le_sum (f := fun i => w i x)
        (fun i _ => (w i).nonneg) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN x))))
    have heq : v x - q x * b x =
        (∑ i ∈ t, w i x * (b (e i) - b x)) - r * b x := by
      simp only [v,q,m,add_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
      ring
    have hs : |∑ i ∈ t, w i x * (b (e i) - b x)| ≤ m x * η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      unfold m
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (w i).nonneg]
      by_cases h : dist (e i) x < 2*r
      · exact mul_le_mul_of_nonneg_left (hosc _ (he i) h) (w i).nonneg
      have hz : w i x = 0 := (w i).zero_of_le_dist (by rw [dist_comm]; exact le_of_not_gt h)
      simp [hz]
    rw [hg, div_sub' (hq x).ne', abs_div, abs_of_pos (hq x), div_le_iff₀ (hq x), heq]
    refine (abs_sub _ _).trans ((add_le_add hs (show |r * b x| ≤ r*B from ?_)).trans ?_)
    · rw [abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hb x hx) hr.le
    · rw [add_mul, mul_comm η]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr.le) hη)
        (le_mul_of_one_le_right (mul_nonneg hr.le hB)
          (h1.trans (le_add_of_nonneg_right hr.le)))

/-- Select from the given countable family. There is no nesting
condition on its enumeration. -/
theorem dense_pointwise (hS : IsCompact S) (dense : DenseOnSurface S f)
    (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B) :
    ∃ j : ℕ → ℕ, (∀ n, ∀ x ∈ S, |f (j n) x| ≤ B + 1) ∧
      ∀ x ∈ S, ContinuousWithinAt b S x →
        Tendsto (fun n => f (j n) x) atTop (𝓝 (b x)) := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    exact ⟨fun _ => 0,by simp,by simp⟩
  choose g hg osc using fun n => smooth_average hS h hB hb (mesh_pos n)
  have sel (n) : ∃ i, ∀ x ∈ S, |f i x - g n x| < mesh n := by
    obtain ⟨_,_,_,h'⟩ := dense (g n)
    obtain ⟨i,_,hi⟩ := h' _ (mesh_pos n)
    exact ⟨i,hi⟩
  choose j hj using sel
  refine ⟨j,fun n x hx => ?_,fun x hx hc => ?_⟩
  · have hm : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [hm,hj n x hx,hg n x,abs_sub_abs_le_abs_sub (f (j n) x) (g n x)]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hc'⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos hε)
    have ht : Tendsto (fun n => mesh n * (B+1)) atTop (𝓝 0) := by
      simpa using Cut.mesh_small.mul_const (B+1)
    filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds (half_pos hδ)),
      ht.eventually_lt_const (half_pos hε)] with n hn hm
    have ho := osc n x hx (ε/2) (half_pos hε).le (fun y hy hd => by
      simpa only [Real.dist_eq] using (hc' hy (by linarith only [hd, hn])).le)
    rw [Real.dist_eq]
    exact (abs_sub_le _ (g n x) _).trans_lt (by linarith only [hm,ho,hj n x hx])

/-- Actual area mean-square density, including the empty surface. -/
theorem dense_l2 (hS : IsCompact S) {A : ℝ} (area : Growth (surfaceMeasure S) A 0)
    (dense : DenseOnSurface S f) (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B)
    (hm : Measurable b) (hc : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) :
    ∃ j : ℕ → ℕ, (∀ n, ∀ x ∈ S, |f (j n) x| ≤ B + 1) ∧
      Tendsto (fun n => ∫ x, (b x - f (j n) x)^2 ∂surfaceMeasure S) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (b - ⇑(f (j n))) 2 (surfaceMeasure S)) atTop (𝓝 0) := by
  have := AreaSplit.finite_surface hS area
  obtain ⟨j,hj,hl⟩ := dense_pointwise hS dense hB hb
  let e := fun n x => b x - f (j n) x
  have he (n) : Measurable (e n) := hm.sub (f (j n)).continuous.measurable
  have hsq (n) : ∀ᵐ x ∂surfaceMeasure S, ‖(e n x)^2‖ ≤ (B+(B+1))^2 := by
    filter_upwards [AreaSplit.ae_surface hS] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb x hx) (hj n x hx))) _
  have ht : Tendsto (fun n => ∫ x, (e n x)^2 ∂surfaceMeasure S) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := surfaceMeasure S)
      (F := fun n x => (e n x)^2) (f := fun _ => (0:ℝ)) (fun _ => (B+(B+1))^2)
      (fun n => ((he n).pow_const 2).aestronglyMeasurable) (integrable_const _) hsq ?_
    · simpa only [integral_zero] using h
    · filter_upwards [AreaSplit.ae_surface hS,hc] with x hx hcx
      simpa [e] using ((tendsto_const_nhds (x := b x)).sub (hl x hx hcx)).pow 2
  refine ⟨j,hj,ht, eLpNorm_zero_of_meanSquare (f := e)
    (Eventually.of_forall fun n => (he n).aestronglyMeasurable) ?_⟩
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  have hi : Integrable (fun x => (e n x)^2) (surfaceMeasure S) :=
    Integrable.of_bound ((he n).pow_const 2).aestronglyMeasurable _ (hsq n)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

end QuarticField.GridSurface
end
