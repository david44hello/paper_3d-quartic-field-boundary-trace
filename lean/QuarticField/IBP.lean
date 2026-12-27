-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

-- Modified to import the standalone finite quartic probability law.
public import QuarticField.Finite

@[expose] public section

open MeasureTheory
open MvPolynomial (C X eval_C eval_X)

noncomputable section

namespace LatticeGibbs.Quartic

variable {V : Type} [Fintype V] [DecidableEq V]
variable (J : V → V → ℝ) (h r lam : V → ℝ)

omit [DecidableEq V] in
theorem integrable_coord_pow (hlam : ∀ i, 0 < lam i) (i : V) (n : ℕ) :
    Integrable (fun x : V → ℝ => x i ^ n) (gibbsMeasure J h r lam) := by
  simpa only [map_pow, eval_X] using
    integrable_eval J h r lam hlam (X i ^ n)

omit [DecidableEq V] in
theorem integrable_coord_pow_mul_pow (hlam : ∀ i, 0 < lam i)
    (i j : V) (m n : ℕ) :
    Integrable (fun x : V → ℝ => x i ^ m * x j ^ n)
      (gibbsMeasure J h r lam) := by
  convert integrable_eval J h r lam hlam (X i ^ m * X j ^ n) using 1
  funext x
  rw [map_mul, map_pow, map_pow, eval_X, eval_X]

omit [DecidableEq V] in
theorem integrable_coord_pow_mul (hlam : ∀ i, 0 < lam i)
    (i j : V) (n : ℕ) :
    Integrable (fun x : V → ℝ => x i ^ n * x j)
      (gibbsMeasure J h r lam) := by
  simpa only [pow_one] using
    integrable_coord_pow_mul_pow J h r lam hlam i j n 1

theorem hasLineDerivAt_logWeight (hJ : ∀ i j, J i j = J j i)
    (i : V) (x : V → ℝ) :
    HasLineDerivAt ℝ (logWeight J h r lam)
      (h i - r i * x i - 4 * lam i * x i ^ 3 + ∑ j, J i j * x j)
      x (Pi.single i 1) := by
  let v : V → ℝ := Pi.single i 1
  let y (t : ℝ) := x + t • v
  have hy0 : y 0 = x := by simp [y]
  have dy (a : V) : HasDerivAt (fun t => y t a) (v a) 0 := by
    change HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0
    exact (hasDerivAt_mul_const (v a)).const_add (x a)
  have hv (F : V → ℝ) : (∑ a, F a * v a) = F i :=
    dotProduct_single_one F i
  have hsite : HasDerivAt
      (fun t => ∑ a, (h a * y t a - (r a / 2) * y t a ^ 2 - lam a * y t a ^ 4))
      (∑ a, (h a - r a * x a - 4 * lam a * x a ^ 3) * v a) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have d₂ := ((dy a).fun_pow 2).const_mul (r a / 2)
    have d₄ := ((dy a).fun_pow 4).const_mul (lam a)
    refine ((((dy a).const_mul (h a)).fun_sub d₂).fun_sub d₄).congr_deriv ?_
    norm_num [hy0]
    ring
  have hpair : HasDerivAt
      (fun t => ∑ a, ∑ b, J a b * y t a * y t b)
      (∑ a, ∑ b, (J a b * x b * v a + J b a * x a * v b)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    refine (((dy a).const_mul (J a b)).fun_mul (dy b)).congr_deriv ?_
    simp only [hy0, hJ b a]
    ring
  unfold HasLineDerivAt logWeight
  refine (hsite.fun_add (hpair.const_mul (1 / 2))).congr_deriv ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hv]
  ring

theorem hasLineDerivAt_weight (hJ : ∀ i j, J i j = J j i)
    (i : V) (x : V → ℝ) :
    HasLineDerivAt ℝ (weight J h r lam)
      (weight J h r lam x *
        (h i - r i * x i - 4 * lam i * x i ^ 3 + ∑ j, J i j * x j))
      x (Pi.single i 1) := by
  have hd := hasLineDerivAt_logWeight J h r lam hJ i x
  unfold HasLineDerivAt at hd ⊢
  simpa only [weight, zero_smul, add_zero] using hd.exp

theorem integration_by_parts_pow (hJ : ∀ i j, J i j = J j i)
    (hlam : ∀ i, 0 < lam i) (i : V) (n : ℕ) :
    (∫ x : V → ℝ, ((n : ℝ) + 1) * x i ^ n ∂gibbsMeasure J h r lam) =
      -(∫ x : V → ℝ,
        (h i - r i * x i - 4 * lam i * x i ^ 3 + ∑ j, J i j * x j) *
          x i ^ (n + 1) ∂gibbsMeasure J h r lam) := by
  let D (x : V → ℝ) :=
    h i - r i * x i - 4 * lam i * x i ^ 3 + ∑ j, J i j * x j
  have hg (x : V → ℝ) :
      HasLineDerivAt ℝ (fun y : V → ℝ => y i ^ (n + 1))
        (((n : ℝ) + 1) * x i ^ n) x (Pi.single i 1) := by
    simpa only [HasLineDerivAt, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      using ((hasDerivAt_id' (0 : ℝ)).const_add (x i)).fun_pow (n + 1)
  have hf'g :
      Integrable (fun x : V → ℝ => weight J h r lam x * D x * x i ^ (n + 1)) := by
    let p : MvPolynomial V ℝ :=
      C (h i) - C (r i) * X i - C (4 * lam i) * X i ^ 3 +
        ∑ j, C (J i j) * X j
    convert integrable_weight_mul_eval J h r lam hlam (p * X i ^ (n + 1)) using 1
    funext x
    rw [map_mul, map_pow, eval_X, mul_assoc]
    have he : MvPolynomial.eval x p = D x := by
      unfold p D
      rw [map_add, map_sub, map_sub, map_mul, map_mul, map_pow, map_sum, eval_C, eval_C,
        eval_C, eval_X]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, eval_C, eval_X]
    rw [he]
  have hfg' :
      Integrable (fun x : V → ℝ =>
        weight J h r lam x * (((n : ℝ) + 1) * x i ^ n)) := by
    convert integrable_weight_mul_eval J h r lam hlam (C ((n : ℝ) + 1) * X i ^ n) using 1
    funext x
    rw [map_mul, map_pow, eval_C, eval_X]
  have hfg :
      Integrable (fun x : V → ℝ => weight J h r lam x * x i ^ (n + 1)) := by
    simpa only [map_pow, eval_X] using
      integrable_weight_mul_eval J h r lam hlam (X i ^ (n + 1))
  have hibp :
      (∫ x : V → ℝ, weight J h r lam x * (((n : ℝ) + 1) * x i ^ n)) =
        -(∫ x : V → ℝ, weight J h r lam x * D x * x i ^ (n + 1)) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (V → ℝ)))
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := weight J h r lam)
      (f' := fun x => weight J h r lam x * D x)
      (g := fun x => x i ^ (n + 1))
      (g' := fun x => ((n : ℝ) + 1) * x i ^ n)
      (v := Pi.single i 1)
      hf'g hfg' hfg
      (fun x _ => hasLineDerivAt_weight J h r lam hJ i x)
      (fun x _ => hg x)
  rw [integral_gibbsMeasure J h r lam hlam, integral_gibbsMeasure J h r lam hlam]
  simpa only [gibbsMean, D, mul_assoc, neg_div] using
    congrArg (fun z : ℝ => z / partitionFn J h r lam) hibp

/-- The finite quartic moment recursion for symmetric couplings, including diagonal terms.
The site type is in `Type` as required by `Quartic.gibbsMeasure`. -/
theorem moment_recursion (hJ : ∀ i j, J i j = J j i)
    (hlam : ∀ i, 0 < lam i) (i : V) (n : ℕ) :
    let q := gibbsMeasure J h r lam
    4 * lam i * (∫ x : V → ℝ, x i ^ (n + 4) ∂q) =
      ((n : ℝ) + 1) * (∫ x : V → ℝ, x i ^ n ∂q) +
      h i * (∫ x : V → ℝ, x i ^ (n + 1) ∂q) -
      r i * (∫ x : V → ℝ, x i ^ (n + 2) ∂q) +
      ∑ j, J i j * (∫ x : V → ℝ, x i ^ (n + 1) * x j ∂q) := by
  dsimp only
  have hexpand (x : V → ℝ) :
      (h i - r i * x i - 4 * lam i * x i ^ 3 + ∑ j, J i j * x j) *
          x i ^ (n + 1) =
        h i * x i ^ (n + 1) - r i * x i ^ (n + 2) -
          4 * lam i * x i ^ (n + 4) +
          ∑ j, J i j * (x i ^ (n + 1) * x j) := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    · simp only [pow_add]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hh := (integrable_coord_pow J h r lam hlam i (n + 1)).const_mul (h i)
  have hr := (integrable_coord_pow J h r lam hlam i (n + 2)).const_mul (r i)
  have hl := (integrable_coord_pow J h r lam hlam i (n + 4)).const_mul (4 * lam i)
  have hmix : ∀ j ∈ (Finset.univ : Finset V),
      Integrable (fun x : V → ℝ => J i j * (x i ^ (n + 1) * x j))
        (gibbsMeasure J h r lam) :=
    fun j _ => (integrable_coord_pow_mul J h r lam hlam i j (n + 1)).const_mul (J i j)
  have hibp := integration_by_parts_pow J h r lam hJ hlam i n
  simp_rw [hexpand] at hibp
  rw [integral_add ((hh.sub' hr).sub' hl) (integrable_finsetSum _ hmix),
    integral_sub (hh.sub' hr) hl, integral_sub hh hr,
    integral_finsetSum _ hmix] at hibp
  simp only [integral_const_mul] at hibp
  linear_combination -hibp

end LatticeGibbs.Quartic

end
