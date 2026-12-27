-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Four
open Function
open scoped ENNReal

/-- The two possible orderings of a pair of real spins. No global
finiteness assumption is needed on the marginal densities. -/
theorem two_terms {a b c d : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ c) (hp : a*b ≤ c*d) :
    a + b ≤ c + d := by
  by_cases h : c + d = ⊤
  · rw [h]; exact le_top
  obtain ⟨hc,hd⟩ := ENNReal.add_ne_top.mp h
  by_cases hc0 : c = 0
  · simp [nonpos_iff_eq_zero.mp (ha.trans_eq hc0), nonpos_iff_eq_zero.mp (hb.trans_eq hc0)]
  have hat := ne_top_of_le_ne_top hc ha
  have hbt := ne_top_of_le_ne_top hc hb
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hc hd) hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hat,hbt⟩) h,
    ENNReal.toReal_add hat hbt, ENNReal.toReal_add hc hd]
  apply le_of_mul_le_mul_left _ (ENNReal.toReal_pos hc0 hc)
  linarith only [hr, mul_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hc ha))
    (sub_nonneg.mpr (ENNReal.toReal_mono hc hb))]

def Ordered {X : Type*} [Min X] [Max X] (a b c d : X → ℝ≥0∞) :=
  ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)

theorem symmetrize {a b c d : ℝ → ℝ≥0∞} (h : Ordered a b c d) (x y : ℝ) :
    a x * b y + a y * b x ≤ c x * d y + c y * d x := by
  have aux (u v : ℝ) (huv : u ≤ v) :
      a u * b v + a v * b u ≤ c u * d v + c v * d u := by
    have hu := h u v
    have hv := h v u
    rw [inf_eq_left.mpr huv, sup_eq_right.mpr huv] at hu
    rw [inf_eq_right.mpr huv, sup_eq_left.mpr huv] at hv
    refine two_terms hu hv ?_
    have hp := mul_le_mul' (h u u) (h v v)
    simp only [inf_idem, sup_idem] at hp
    exact le_trans (le_of_eq (by ac_rfl)) (hp.trans_eq (by ac_rfl))
  rcases le_total x y with hxy | hyx
  · exact aux x y hxy
  · rw [add_comm, add_comm (c x * d y)]; exact aux y x hyx

theorem twice (μ : Measure ℝ) {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, ∫⁻ y, a x * b y + a y * b x ∂μ ∂μ) =
    2 * ((∫⁻ x, a x ∂μ) * (∫⁻ y, b y ∂μ)) := by
  have he (x : ℝ) : (∫⁻ y, a x * b y + a y * b x ∂μ) =
      a x * (∫⁻ y, b y ∂μ) + (∫⁻ y, a y ∂μ) * b x := by
    rw [lintegral_add_left (f := fun y => a x * b y) (measurable_const.mul hb),
      lintegral_const_mul _ hb, lintegral_mul_const _ ha]
  simp_rw [he]
  rw [lintegral_add_left (f := fun x => a x * (∫⁻ y, b y ∂μ)) (ha.mul measurable_const), lintegral_mul_const _ ha,
    lintegral_const_mul _ hb, two_mul]

theorem line (μ : Measure ℝ) {a b c d : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : Ordered a b c d) :
    (∫⁻ x, a x ∂μ) * (∫⁻ y, b y ∂μ) ≤ (∫⁻ x, c x ∂μ) * ∫⁻ y, d y ∂μ := by
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),
    ← twice μ ha hb, ← twice μ hc hd]
  exact lintegral_mono fun x => lintegral_mono fun y => symmetrize h x y

variable {I : Type} [DecidableEq I]

/-- Marginalizing any finite set of coordinates preserves the
four-function inequality on the remaining coordinates. -/
theorem marginal (μ : I → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {a b c d : (I → ℝ) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : Ordered a b c d) (S : Finset I) :
    Ordered (lmarginal μ S a) (lmarginal μ S b) (lmarginal μ S c) (lmarginal μ S d) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    intro x y
    rw [lmarginal_insert a ha hi, lmarginal_insert b hb hi,
      lmarginal_insert c hc hi, lmarginal_insert d hd hi]
    have hm (x : I → ℝ) : Measurable (update x i) := by
      apply Measurable.of_eval
      intro j
      by_cases hj : j = i
      · subst j; simp; exact measurable_id
      simpa only [update_of_ne hj] using (measurable_const (a := x j) : Measurable (fun _ : ℝ => x j))
    refine line (μ i) ((ha.lmarginal μ).comp (hm x)) ((hb.lmarginal μ).comp (hm y))
      ((hc.lmarginal μ).comp (hm _)) ((hd.lmarginal μ).comp (hm _)) ?_
    intro u v
    have low : update x i u ⊓ update y i v = update (x ⊓ y) i (u ⊓ v) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have high : update x i u ⊔ update y i v = update (x ⊔ y) i (u ⊔ v) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    simpa only [low, high, comp_apply] using ih (update x i u) (update y i v)

omit [DecidableEq I] in
theorem product [Fintype I] (μ : I → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {a b c d : (I → ℝ) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : Ordered a b c d) :
    (∫⁻ x, a x ∂Measure.pi μ) * (∫⁻ y, b y ∂Measure.pi μ) ≤
      (∫⁻ x, c x ∂Measure.pi μ) * ∫⁻ y, d y ∂Measure.pi μ := by
  simpa only [lmarginal_univ] using marginal μ ha hb hc hd h Finset.univ 0 0

end Four

end QuarticField
end
