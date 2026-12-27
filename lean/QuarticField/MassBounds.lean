-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.EntireTilt
public import QuarticField.PairLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mass
open Real

theorem den_integral {I : Type} [Fintype I] (p : Family I) (t : ℝ) :
    den p t = ∫ x, exp (t*center p x) ∂(prob p 0).toMeasure := by
  simp_rw [factor, integral_const_mul, int_one, mul_one]

theorem strip {I : Type} [Fintype I] (p : Family I) {t R : ℝ} (ht : |t| ≤ R) :
    den p t ≤ den p R + den p (-R) := by
  rw [den_integral p t, den_integral p R, den_integral p (-R),
    ← integral_add (exponential_integrable _ _) (exponential_integrable _ _)]
  refine integral_mono (exponential_integrable _ _)
    ((exponential_integrable _ _).add (exponential_integrable _ _)) fun x => ?_
  rcases le_total 0 (center p x) with hx|hx
  · exact le_add_of_le_of_nonneg
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hx)) (exp_pos _).le
  · exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (abs_le.mp ht).1 hx))

end Mass

namespace ReferencePair
open Real PeriodicMass Continuation

variable {p : Parameters}

theorem Bound.mean_energy (h : Bound p) (t : ℝ) (s : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |Mass.expected (family p s n) 0 - Mass.expected (family p s n) t| ≤ C := by
  obtain ⟨A,_,ha⟩ := h 0 s
  obtain ⟨B,_,hb⟩ := h t s
  refine ⟨(side s : ℝ)^3 / 2 * (A+B), ?_⟩
  filter_upwards [ha,hb] with n h1 h2
  have hdiag (m : ℝ) (x : Torus n s) :
      moment p s n m x = Surface.base {p with mass := m} n s x x := by
    rw [moment,torus,Surface.base_eq]; simp only [sq]
  have ht (x : Torus n s) : |moment p s n 0 x - moment p s n t x| ≤ A+B := by
    rw [hdiag, hdiag]
    refine (abs_sub_le _ (green n (Geometry.lift x x)) _).trans (add_le_add (h1 x x) ?_)
    rw [abs_sub_comm]; exact h2 x x
  rw [expected,expected, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos
    (half_pos (pow_pos (mesh_pos _) 3))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ht x)) (half_pos (pow_pos (mesh_pos n) 3)).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← volume_eq s n]
  ring

theorem Bound.real_den (h : Bound p) (t : ℝ) (s : ℕ) :
    ∃ C : ℝ, ∀ n, Mass.den (family p s n) t ≤ C := by
  obtain ⟨B,hB⟩ := h.mean_energy t s
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  let f := fun n => Mass.den (family p s n) t
  obtain ⟨M,hM⟩ := ((Set.finite_Iic N).image f).bddAbove
  refine ⟨max M (exp (|t| * B)), fun n => ?_⟩
  rcases le_total n N with hn|hn
  · exact le_max_of_le_left (hM (Set.mem_image_of_mem f hn))
  apply le_max_of_le_right
  refine (Mass.upper _ _).trans (exp_le_exp.mpr ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hN n hn) (abs_nonneg _)

theorem Bound.disk (h : Bound p) (s : ℕ) (R : ℝ) :
    ∃ M : ℝ, ∀ n (z : ℂ), ‖z‖ ≤ R → Mass.den (family p s n) z.re ≤ M := by
  obtain ⟨A,ha⟩ := h.real_den R s
  obtain ⟨B,hb⟩ := h.real_den (-R) s
  exact ⟨A+B,fun n z hz => (Mass.strip _ ((Complex.abs_re_le_norm z).trans hz)).trans
    (add_le_add (ha n) (hb n))⟩

/-- Analytic continuation for any nonnegative bounded observables,
which may depend on the mesh but not on the mass. -/
theorem continue_bounded (h : Bound p) (s : ℕ)
    (F : ∀ n, (Torus n s → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, Measurable (F n)) (hb : ∀ n x, F n x ∈ Set.Icc (0:ℝ) B)
    {u v : ℝ} (huv : u < v)
    (hi : ∀ t ∈ Set.Ioo u v, ∃ x, Tendsto (fun n => ∫ φ, F n φ ∂(torus p s n t).toMeasure)
      atTop (𝓝 x)) :
    ∀ t, ∃ x, Tendsto (fun n => ∫ φ, F n φ ∂(torus p s n t).toMeasure) atTop (𝓝 x) := by
  let D := fun n => Mass.denominator (family p s n)
  let N := fun n => Mass.numerator (family p s n) (F n)
  have hd : LocBound D := by
    intro R _
    obtain ⟨M,hM⟩ := h.disk s R
    exact ⟨M,fun n z hz => (Mass.denominator_bound _ _).trans (hM n z hz)⟩
  have hn : LocBound N := by
    intro R _
    obtain ⟨M,hM⟩ := h.disk s R
    exact ⟨M*B,fun n z hz => (Mass.numerator_bound _ (hf n) (hb n) z).trans
      (mul_le_mul_of_nonneg_right (hM n z hz) hB)⟩
  have h0 (t : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖D n t‖ := by
    refine ⟨1,one_pos,Eventually.of_forall fun n => ?_⟩
    dsimp only [D]
    rw [Mass.denominator_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Mass.den_pos _ _)]
    exact Mass.lower _ _
  have eq (n : ℕ) (t : ℝ) :
      N n t / D n t = ((∫ φ, F n φ ∂(torus p s n t).toMeasure : ℝ) : ℂ) := by
    rw [← prob_eq]
    exact Mass.quotient _ (hf n) (fun x => (hb n x).1) t
  have ht (t : ℝ) (h : t ∈ Set.Ioo u v) : ∃ z, Tendsto (fun n => N n t / D n t) atTop (𝓝 z) := by
    obtain ⟨x,hx⟩ := hi t h
    simp_rw [eq]
    exact ⟨x, (Complex.continuous_ofReal.tendsto _).comp hx⟩
  intro t
  obtain ⟨z,hz⟩ := ratios_limit hn hd
    (fun n => Mass.numerator_entire _ (hf n) (hb n)) (fun n => Mass.denominator_entire _)
    h0 huv ht t
  simp_rw [eq] at hz
  exact ⟨z.re, (Complex.continuous_re.tendsto z).comp hz⟩

end ReferencePair

end QuarticField
end
