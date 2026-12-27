-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NoisyResponse

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace QuarticField.SoftHessian

open Surface PinGradient
variable {I : Type} [Fintype I] {B : Type*}
variable {m v : I → ℝ} {G : I → I → ℝ} {a d k A : ℝ}

/-- In a mean-zero direction the cross term vanishes. The remaining
second moment is nonnegative for nonnegative weights. -/
theorem weighted_square {w : I → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hv : ∑ j, w j * v j = 0) (x : ℝ) :
    (∑ j, w j) * x^2 ≤ ∑ j, w j * (x - v j)^2 := by
  have he : (∑ j, w j * (x - v j)^2) =
      (∑ j, w j) * x^2 - 2 * x * (∑ j, w j * v j) + ∑ j, w j * (v j)^2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, hv, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _))

/-- A single bump may be chosen independently for each i. Its support
must be close enough to i for the lower pair estimate. -/
theorem one_bump (hm : ∀ j, 0 ≤ m j) (hk : 0 < k) (hd : 0 ≤ d)
    (i : I) (hG : ∀ j, 0 ≤ G i j) {b : I → ℝ} (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1)
    (mass : a/k^2 ≤ ∑ j, m j * b j) (near : ∀ j, b j ≠ 0 → d*k ≤ G i j)
    (hv : ∑ j, m j * b j * v j = 0) :
    d*a/k * (v i)^2 ≤ ∑ j, m j * G i j * (v i - v j)^2 := by
  calc
    _ = d*k * (a/k^2 * (v i)^2) := by field_simp
    _ ≤ d*k * ((∑ j, m j * b j) * (v i)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mass (sq_nonneg _)) (by positivity)
    _ ≤ d*k * (∑ j, m j * b j * (v i - v j)^2) :=
      mul_le_mul_of_nonneg_left (weighted_square (w := fun j => m j * b j)
        (fun j => mul_nonneg (hm j) (hb j).1) hv (v i)) (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h : d*k * b j ≤ G i j := by
        by_cases hz : b j = 0
        · rw [hz, mul_zero]; exact hG j
        exact (mul_le_of_le_one_right (mul_nonneg hd hk.le) (hb j).2).trans (near j hz)
      exact (show d*k * (m j * b j * (v i - v j)^2) =
        m j * (d*k * b j) * (v i - v j)^2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hm j)) (sq_nonneg _))

/-- Finite sampling hypotheses for a family of bumps. Disjointness and
smoothness can be used to construct such data, but the inequality only
uses a local mass witness at each observed site. -/
structure Cover (m : I → ℝ) (G : I → I → ℝ) (k a d : ℝ)
    (b : B → Fixed m → ℝ) : Prop where
  unit : ∀ q j, b q j ∈ Set.Icc (0 : ℝ) 1
  localMass : ∀ i : Fixed m, ∃ q,
    a/k^2 ≤ ∑ j : Fixed m, m j.val * b q j ∧
    ∀ j : Fixed m, b q j ≠ 0 → d*k ≤ G i.val j.val

def Fibre (m : I → ℝ) (b : B → Fixed m → ℝ) (v : I → ℝ) : Prop :=
  ∀ q, ∑ j : Fixed m, m j.val * b q j * v j.val = 0

variable {b : B → Fixed m → ℝ}

theorem Cover.row_lower (cover : Cover m G k a d b) (hm : ∀ j, 0 ≤ m j)
    (hk : 0 < k) (hd : 0 ≤ d) (hG : ∀ i j, 0 ≤ G i j) (hv : Fibre m b v)
    (i : Fixed m) :
    d*a/k * (v i.val)^2 ≤ ∑ j, m j * G i.val j * (v i.val - v j)^2 := by
  obtain ⟨q, mass, near⟩ := cover.localMass i
  rw [NoisyResponse.sum_onPins m _ (fun j hj => by simp [hj])]
  exact one_bump (m := NoisyResponse.onPins m m) (G := NoisyResponse.onPairs m G)
    (v := NoisyResponse.onPins m v) (fun j => hm j.val) hk hd i
    (fun j => hG i.val j.val) (cover.unit q) mass near (hv q)

theorem Cover.energy_lower (cover : Cover m G k a d b) (hm : ∀ j, 0 ≤ m j)
    (hk : 0 < k) (hd : 0 ≤ d) (hG : ∀ i j, 0 ≤ G i j) (hv : Fibre m b v) :
    d*a/k * square m v ≤ energy m G v := by
  rw [square, Finset.mul_sum, energy]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : m i = 0
  · simp [hi]
  have hr := cover.row_lower hm hk hd hG hv ⟨i, hi⟩
  refine (mul_left_comm _ _ _).trans_le ((mul_le_mul_of_nonneg_left hr (hm i)).trans_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Insert the soft-average energy gain into the quarter-coefficient
Hessian estimate. Q may be any directional quadratic form value. -/
theorem Cover.gain (cover : Cover m G k a d b) (hm : ∀ j, 0 ≤ m j)
    (hk : 0 < k) (hd : 0 ≤ d) (hG : ∀ i j, 0 ≤ G i j) (hv : Fibre m b v)
    {Q : ℝ} (hq : -A * Real.sqrt k * square m v + k^2/4 * energy m G v ≤ Q) :
    (d*a*k/4 - A * Real.sqrt k) * square m v ≤ Q := by
  have he := mul_le_mul_of_nonneg_left (cover.energy_lower hm hk hd hG hv)
    (show 0 ≤ k^2/4 by positivity)
  rw [show k^2/4 * (d*a/k * square m v) = d*a*k/4 * square m v by field_simp] at he
  exact le_trans (by linarith only [he]) hq

/-- An explicit mesh-independent threshold. -/
theorem large_gain (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (large : (8*A / (d*a))^2 ≤ k) :
    d*a*k/8 ≤ d*a*k/4 - A * Real.sqrt k := by
  have h := (div_le_iff₀ (mul_pos hd ha)).mp (Real.le_sqrt_of_sq_le large)
  have he := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg k)
  rw [mul_right_comm (Real.sqrt k), Real.mul_self_sqrt hk.le] at he
  linarith only [he]

section Convolution
open NoisyResponse
variable {J : I → I → ℝ} {r : I → ℝ} {L : ℝ} (h y : I → ℝ)

/-- On the fibre of the bump observations the negative log of the
actual Gaussian convolution gains d a k / 4 before the row error. -/
theorem Cover.hessian_gain (cover : Cover m (penalized J r L m k) k a d b)
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hd : 0 ≤ d)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (hv : Fibre m b v) :
    (d*a*k/4 - A * Real.sqrt k) * square m v ≤
      deriv (deriv (fun t => -Real.log (convolution J h r L m k (Affine.move y v t)))) 0 := by
  have hc := posterior_cov J h r L m k y spin hl sym nn
  exact cover.gain hm hk hd (fun i j => (hc i j).1.trans (hc i j).2) hv
    (hessian_lower J h r L m k y v spin hl sym nn hk hm hr)

/-- Uniform lower Hessian bound along directions in the fibre,
where every weighted observation of the direction vanishes.
Coordinates of zero mass do not contribute to the squared norm. -/
theorem Cover.coercive (cover : Cover m (penalized J r L m k) k a d b)
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k) (hv : Fibre m b v) :
    d*a*k/8 * square m v ≤
      deriv (deriv (fun t => -Real.log (convolution J h r L m k (Affine.move y v t)))) 0 :=
  (mul_le_mul_of_nonneg_right (large_gain hk ha hd large) (square_nonneg hm v)).trans
    (cover.hessian_gain h y spin hl sym nn hk hm hd.le hr hv)

end Convolution

end QuarticField.SoftHessian
end
