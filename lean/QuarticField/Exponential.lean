-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ZeroMode

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Bump
open Critical PeriodicMass Real

variable {I : Type} [Fintype I]

theorem mean_exp [Nonempty I] (f : I → ℝ) :
    exp (mean f) ≤ mean (fun i => exp (f i)) := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h (i) : exp (mean f) * ((f i - mean f) + 1) ≤ exp (f i) :=
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
      (by rw [← exp_add, add_sub_cancel])
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at he
  have hs : (Fintype.card I:ℝ)*mean f = ∑ i, f i := mul_div_cancel₀ _ hn.ne'
  rw [hs,sub_self,zero_add] at he
  exact (le_div_iff₀ hn).mpr he

theorem mean_scalar (t : ℝ) (f : I → ℝ) :
    mean (fun i => t*f i) = t * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

variable {n s : ℕ} {p : Parameters}

theorem translate_exp (p : Parameters) (m t : ℝ) (f : (Torus n s → ℝ) → ℝ)
    (hi : ∀ z : Torus n s, Integrable (fun φ => exp (t*f (fun i => φ (z+i))))
      (torus p s n m).toMeasure) :
    (∫ φ, exp (t*mean (fun z => f (fun i => φ (z+i)))) ∂(torus p s n m).toMeasure) ≤
      ∫ φ, exp (t*f φ) ∂(torus p s n m).toMeasure := by
  let g := fun z (φ : Torus n s → ℝ) => exp (t*f (fun i => φ (z+i)))
  have he (φ) : exp (t*mean (fun z => f (fun i => φ (z+i)))) ≤ mean (fun z => g z φ) := by
    rw [← mean_scalar]
    exact mean_exp _
  have hj (z) (_ : z ∈ Finset.univ) : Integrable (g z) (torus p s n m).toMeasure := hi z
  have h : Integrable (fun φ => mean (fun z => g z φ)) (torus p s n m).toMeasure :=
    (integrable_finsetSum _ hj).div_const _
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => (exp_pos _).le)) h
    (ae_of_all _ he)).trans_eq ?_
  have eq (z) : (∫ φ, g z φ ∂(torus p s n m).toMeasure) =
      ∫ φ, exp (t*f φ) ∂(torus p s n m).toMeasure :=
    translation p s n m z (fun φ => exp (t*f φ))
  change (∫ φ, (∑ z, g z φ) / Fintype.card (Torus n s) ∂(torus p s n m).toMeasure) = _
  rw [integral_div, integral_finsetSum _ hj]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_pos.ne'

theorem translate_integrable (p : Parameters) (m : ℝ) {F : (Torus n s → ℝ) → ℝ}
    (hf : Measurable F) (hi : Integrable F (torus p s n m).toMeasure) (z : Torus n s) :
    Integrable (fun φ => F (fun i => φ (z+i))) (torus p s n m).toMeasure := by
  let ν := (torus p s n m).toMeasure
  let u := fun φ : Torus n s → ℝ => fun i => φ (z+i)
  have hm : Measurable u := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : ν.map u = ν := by
    refine Measure.ext fun S hs => ?_
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ν.map u).real S = ν.real S
    rw [← integral_indicator_one hs, ← integral_indicator_one hs, integral_map hm.aemeasurable
      (measurable_one.indicator hs).aestronglyMeasurable]
    exact translation p s n m z _
  refine (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp ?_
  rw [he]
  exact hi

theorem smear_mean (s : ℕ) {f : Test} (hp : Plateau f) {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : ℝ, (1/4:ℝ)^3 ≤ A ∧ ∀ φ : Torus n s → ℝ,
      mean (fun z => torusField n s (fun i => φ (z+i)) f) = A * mean φ := by
  obtain ⟨S,hS⟩ := Evaluation.sites_finite n (show IsCompact (tsupport f) from f.hasCompactSupport)
  have hs (z : Site) (hz : f (point n z) ≠ 0) := hS z (subset_tsupport f hz)
  let u := fun i : ↥S => (fun j => (i.val j : ZMod (period n s)))
  let w := fun i : ↥S => mesh n^3 * f (point n i.val)
  refine ⟨∑ i, w i, ?_, ?_⟩
  · simp only [w, ← Finset.mul_sum, Finset.sum_coe_sort S (fun z => f (point n z))]
    exact mass_lower hp hn hs
  have he (φ) : torusField n s φ f = linear w u φ := by
    rw [torusField, tsum_eq_sum (s := S) (fun z hz => by
      have h0 : f (point n z) = 0 := by_contra fun h => hz (hs z h)
      rw [h0,zero_mul]), Finset.mul_sum, ← Finset.sum_coe_sort]
    unfold linear
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  intro φ
  simp_rw [he]
  exact translate_linear w u φ

theorem all_tilts (hw : Inputs.ChartMoments p) (m : ℝ) (s : ℕ) (t : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      (∫ φ, exp (t*PeriodicMass.average s n φ) ∂(torus p s n m).toMeasure) ≤ B := by
  obtain ⟨f,hf⟩ := exists_plateau
  let L := |t| / ((1/4:ℝ)^3)
  have hL : 0 ≤ L := by unfold L; positivity
  have hchart : tsupport (L • f) ⊆ chart s := by
    have hs : (2:ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
    exact (tsupport_smul_subset_right (fun _ : Space => L) f).trans
      (hf.2.1.trans (Metric.closedBall_subset_ball (by linarith)))
  obtain ⟨B,hB⟩ := hw m s (L • f) hchart
  refine ⟨B+B,?_⟩
  filter_upwards [hB,eventually_ge_atTop 1] with n h hn
  obtain ⟨hi,hj,hu,hv⟩ := h
  obtain ⟨A,ha,he⟩ := smear_mean s hf hn
  have ha' : 0 < A := lt_of_lt_of_le (by norm_num) ha
  let X := fun φ => torusField n s φ f
  let μ := (torus p s n m).toMeasure
  have hX : Measurable X := (measurable_pi_apply f).comp (measurable_torusField _ _)
  have h1 (φ) : torusField n s φ (L • f) = L * X φ :=
    (Evaluation.torus_atomic n s φ).local.2.1 _ _
  simp_rw [h1] at hi hj hu hv
  have ht : |t/A| ≤ L := by
    rw [abs_div,abs_of_pos ha']
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) ha
  have hdom (φ) : exp (t/A * X φ) ≤ exp (L * X φ) + exp (-(L * X φ)) := by
    rcases le_total 0 (X φ) with hx|hx
    · exact le_add_of_le_of_nonneg
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hx)) (exp_pos _).le
    rw [← neg_mul]
    exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (abs_le.mp ht).1 hx))
  have hm : Measurable (fun φ => exp (t/A * X φ)) := by fun_prop
  have hInt : Integrable (fun φ => exp (t/A * X φ)) μ := by
    refine (hi.add hj).mono' hm.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hdom φ
  have hb := translate_exp p m (t/A) X (fun z => translate_integrable p m hm hInt z)
  have eq (φ : Torus n s → ℝ) :
      t/A * mean (fun z => X (fun i => φ (z+i))) = t * PeriodicMass.average s n φ := by
    unfold X
    rw [he,torus_mean, ← mul_assoc, div_mul_cancel₀ _ ha'.ne']
  simp_rw [eq] at hb
  refine hb.trans ((integral_mono hInt (hi.add hj) hdom).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  exact add_le_add hu hv

end Bump

end QuarticField
end
