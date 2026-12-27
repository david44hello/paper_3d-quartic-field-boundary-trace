-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NoisyLaw
public import QuarticField.SoftHessian
public import QuarticField.ProjectNoise

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Denoise

namespace Inputs
end Inputs

namespace FibreVariance
open PinGradient NoisyResponse SoftHessian Surface QuarticField.Affine LatticeGibbs.Quartic

variable {I : Type} [Fintype I] {m : I → ℝ} {r q : ℕ} (σ : Fin r ≃ Fixed m)
  {J : I → I → ℝ} {h R : I → ℝ} {L k a d A C : ℝ} {b : Fin q → Fixed m → ℝ}
  {F : (I → ℝ) → ℝ}

def weights (i : Fin r) := m (σ i).val

def rows (b : Fin q → Fixed m → ℝ) (j : Fin q) (i : Fin r) := b j (σ i)

omit [Fintype I] in
theorem pos (hm : ∀ i, 0 ≤ m i) (j : Fin r) : 0 < weights σ j :=
  lt_of_le_of_ne (hm _) (Ne.symm (σ j).property)

omit [Fintype I] in
theorem extend_move (y v : Vec r) (t : ℝ) :
    extendPins σ (move y v t) = move (extendPins σ y) (extendPins σ v) t := by
  funext i
  by_cases hi : m i ≠ 0 <;> simp [move,extendPins,hi]

theorem centred {v : Vec r} (hz : Posterior.project (weights σ) (rows σ b) v = 0) :
    Fibre m b (extendPins σ v) := by
  intro j
  rw [← σ.sum_comp]
  simp only [extendPins_apply]
  exact congrFun hz j

theorem weighted_sum (f : I → ℝ) :
    (∑ i, m i * f i) = ∑ j, weights σ j * f (σ j).val := by
  rw [sum_onPins m _ (fun i hi => by rw [hi,zero_mul]),← σ.sum_comp]
  rfl

theorem sq_vec (v : Vec r) : square m (extendPins σ v) = square (weights σ) v := by
  unfold square
  rw [weighted_sum σ (fun i => (extendPins σ v i)^2)]
  simp only [extendPins_apply]

theorem sq_const (C : ℝ) : square m (fun _ => C) = square (weights σ) (fun _ => C) :=
  weighted_sum σ (fun _ => C^2)

theorem lip (est : Bounds J h R L m k F C) (y z : Vec r) :
    |e J h R L m k (extendPins σ y) F - e J h R L m k (extendPins σ z) F| ≤
      ∑ i, 2 * C * weights σ i * |y i - z i| := by
  refine (est.lip.bound _ _).trans (le_of_eq ?_)
  simp only [mul_assoc,← Finset.mul_sum]
  rw [weighted_sum σ (fun i => |extendPins σ y i - extendPins σ z i|)]
  simp only [extendPins_apply]

theorem variance (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hb : ∀ φ, |F φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val) :
    let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
    let Y := Posterior.observation w (readPins σ)
    ∃ g : Vec q → ℝ, Measurable g ∧ (∀ z, |g z| ≤ 1) ∧
      (∫ x, (e J h R L m k (extendPins σ (Y x)) F -
        g (Posterior.project (weights σ) (rows σ b) (Y x)))^2 ∂μ) ≤
          square m (fun _ => 2*C) / (d*a*k/8) := by
  have := isProbabilityMeasure_gibbsMeasure J h R (fun _ => L) (fun _ => hl)
  let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
  let Y := Posterior.observation w (readPins σ)
  have hY : Measurable Y := Posterior.observation_meas w (readPins_continuous σ).measurable
  have : IsProbabilityMeasure (μ.map Y) := by
    constructor
    rw [Measure.map_apply hY MeasurableSet.univ,preimage_univ,measure_univ]
  let p := fun y => convolution J h R L m k (extendPins σ y)
  let f := fun y => e J h R L m k (extendPins σ y) F
  have hpos := Posterior.normalizer_pos w
  have hp : Continuous p := by
    have eq : p = fun y => pinDensity σ w J h R L k y / Posterior.normalizer w := by
      funext y
      rw [pinDensity,mul_div_cancel_left₀ _ hpos.ne']
    rw [eq]
    exact (pinDensity_continuous σ w J h R L hl hw).div_const _
  have diff (y v : Vec r) :
      DifferentiableAt ℝ (fun t => -Real.log (p (move y v t))) 0 := by
    simp only [p,extend_move]
    exact (neg_log_deriv J h R L m k (extendPins σ y) (extendPins σ v) hl 0).differentiableAt
  have curv (y v : Vec r) (hz : Posterior.project (weights σ) (rows σ b) v = 0) :
      d*a*k/8 * square (weights σ) v ≤
        deriv (deriv (fun t => -Real.log (p (move y v t)))) 0 := by
    simp only [p,extend_move,← sq_vec σ]
    exact cover.coercive h _ spin hl sym nn hk hm ha hd hr large (centred σ hz)
  have hbound (y) : |f y| ≤ 1 := e_bounded J h R L m k _ hl hb
  obtain ⟨g,hg,hg',hg''⟩ := bl (weights σ) (rows σ b) p (μ.map Y) (Posterior.normalizer w)
    (d*a*k/8) (2*C) f (pos σ hm) hpos (by positivity) (by positivity) hp
    (fun y => convolution_pos J h R L m k _ hl) (noisy_map σ w J h R L hl hw) diff curv
    hbound (lip σ est)
  have hf : Measurable f := est.lip.continuous.measurable.comp (extendPins_continuous σ).measurable
  have hi : Measurable (fun y => (f y - g (Posterior.project (weights σ) (rows σ b) y))^2) :=
    (hf.sub (hg.comp (Posterior.project_measurable _ _))).pow_const 2
  erw [integral_map hY.aemeasurable hi.aestronglyMeasurable,← sq_const σ] at hg''
  exact ⟨g,hg,hg',hg''⟩

end FibreVariance

end QuarticField
end
