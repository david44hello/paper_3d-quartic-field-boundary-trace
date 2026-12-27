-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.WeakMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Weak
open Real
variable {P : ℕ → State} {Q : State} {D F L : Field → ℝ} {B : ℝ}

theorem moments (h : LocalWeak P Q) (hd : Local D) (hp : ∀ X, 0 ≤ D X)
    (hb : ∀ᶠ n in atTop, Integrable (fun x => D x ^ 2) (P n).toMeasure ∧
      (∫ x, D x ^ 2 ∂(P n).toMeasure) ≤ B) (hf : ContinuousObservable F) :
    Tendsto (fun n => ∫ x, D x*F x ∂(P n).toMeasure) atTop (𝓝 (∫ x, D x*F x ∂Q.toMeasure)) := by
  have h2 : Local (fun x => D x ^ 2) :=
    ⟨hd.1.pow_const 2, fun _ _ hx hy hl => (hd.2 _ _ hx hy hl).pow 2⟩
  obtain ⟨hi,hq⟩ := moment_limit h h2 (fun _ => sq_nonneg _) hb
  obtain ⟨M,hm⟩ := hf.2.1
  have hM := (abs_nonneg _).trans (hm 0)
  have hB := (integral_nonneg (μ := Q.toMeasure) (fun x => sq_nonneg (D x))).trans hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := (4*M*B+1)/ε
  have hk : 0 < k := by unfold k; positivity
  have he : M*B/k ≤ ε/4 := by
    rw [div_le_iff₀ hk]
    unfold k; field_simp; linarith
  have hg := cap_obs hd hp hk.le
  have htest : ContinuousObservable (fun x => cap D k x * F x) := by
    refine ⟨hg.1.mul hf.1,⟨k*M,fun x => ?_⟩,fun _ _ hx hy hl =>
      (hg.2.2 _ _ hx hy hl).mul (hf.2.2 _ _ hx hy hl)⟩
    rw [abs_mul, cap, abs_of_nonneg (le_min (hp x) hk.le)]
    exact mul_le_mul (min_le_right _ _) (hm x) (abs_nonneg _) hk.le
  filter_upwards [hb, Metric.tendsto_nhds.mp (h.2.2 _ htest) _ (half_pos hε)] with n hn ht
  have a := trunc_error hk hp hd hf hm hn.1 hn.2
  have b := trunc_error hk hp hd hf hm hi hq
  rw [Real.dist_eq, abs_lt] at ht ⊢
  simp only [expectation] at hq
  constructor <;> linarith only [he, ht.1, ht.2, (abs_le.mp a).1, (abs_le.mp a).2,
    (abs_le.mp b).1, (abs_le.mp b).2]

theorem lift {ν : ProbabilityMeasure SobolevField} (he : ν.map Subtype.val = Q)
    (hl : Measurable L) (hi : Integrable (fun x => exp (L x)) Q.toMeasure) :
    ∃ R : State, R.toMeasure = Q.toMeasure.tilted L ∧ FieldLaw R := by
  subst Q
  have hj : Integrable (fun x : SobolevField => exp (L x.val)) ν.toMeasure :=
    (integrable_map_measure hl.exp.aestronglyMeasurable measurable_subtypeVal.aemeasurable).mp hi
  let μ : ProbabilityMeasure SobolevField :=
    ⟨ν.toMeasure.tilted (L ∘ Subtype.val),isProbabilityMeasure_tilted hj⟩
  refine ⟨μ.map Subtype.val,?_,μ,rfl⟩
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_subtypeVal hs]
  change ν.toMeasure.tilted (L ∘ Subtype.val) _ = _
  rw [tilted_apply_eq_ofReal_integral, tilted_apply_eq_ofReal_integral,
    setIntegral_map hs (hl.exp.div_const _).aestronglyMeasurable measurable_subtypeVal.aemeasurable,
    integral_map measurable_subtypeVal.aemeasurable hl.exp.aestronglyMeasurable]
  rfl

theorem tilted_limit (h : LocalWeak P Q) (hl : Local L)
    (hb : ∀ᶠ n in atTop, Integrable (fun x => exp (L x) ^ 2) (P n).toMeasure ∧
      (∫ x, exp (L x) ^ 2 ∂(P n).toMeasure) ≤ B)
    (R : ℕ → State) (hr : ∀ n, FieldLaw (R n))
    (he : ∀ n, (R n).toMeasure = (P n).toMeasure.tilted L) :
    ∃ T : State, T.toMeasure = Q.toMeasure.tilted L ∧ LocalWeak R T := by
  let D := fun x => exp (L x)
  have hd : Local D := ⟨hl.1.exp,fun _ _ hx hy h => (hl.2 _ _ hx hy h).rexp⟩
  have hp (x) : 0 ≤ D x := (exp_pos _).le
  have h2 : Local (fun x => D x ^ 2) :=
    ⟨hd.1.pow_const 2,fun _ _ hx hy hl => (hd.2 _ _ hx hy hl).pow 2⟩
  have hi := (moment_limit h h2 (fun _ => sq_nonneg _) hb).1
  have hj := ((memLp_two_iff_integrable_sq hd.1.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  have hz : 0 < ∫ x, D x ∂Q.toMeasure := by
    rw [integral_pos_iff_support_of_nonneg hp hj]
    simp [Function.support,D]
  obtain ⟨ν,hν⟩ := h.1
  obtain ⟨T,ht,ht'⟩ := lift hν hl.1 hj
  refine ⟨T,ht,ht',hr,?_⟩
  intro F hf
  have hone : ContinuousObservable (fun _ => 1) :=
    ⟨measurable_const,⟨1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩,
      fun _ _ _ _ _ => tendsto_const_nhds⟩
  have hden := moments h hd hp hb hone
  simp only [mul_one] at hden
  have eq (μ : Measure Field) :
      (∫ x, F x ∂μ.tilted L) = (∫ x, D x*F x ∂μ) / ∫ x, D x ∂μ := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [D, smul_eq_mul, div_mul_eq_mul_div])
  simp_rw [he,ht,eq]
  exact (moments h hd hp hb hf).div hden hz.ne'

end Weak

end QuarticField
end
