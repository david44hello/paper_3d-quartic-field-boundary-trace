-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NoisyResponse
public import QuarticField.Posterior

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal
namespace QuarticField.NoisyResponse

open LatticeGibbs.Quartic Denoise

/-- Extend a vector of observations by zero off the observed layer. -/
def extendPins {I : Type} {m : I → ℝ} {l : ℕ} (σ : Fin l ≃ PinGradient.Fixed m)
    (y : Denoise.Vec l) (i : I) :=
  if h : m i ≠ 0 then y (σ.symm ⟨i,h⟩) else 0

variable {I : Type} {m : I → ℝ} {l : ℕ} (σ : Fin l ≃ PinGradient.Fixed m)

/-- The pin vector in the order used by the independent standard noise. -/
def readPins (φ : I → ℝ) (i : Fin l) := φ (σ i).val

theorem readPins_continuous : Continuous (readPins σ) :=
  continuous_pi fun i => continuous_apply (σ i).val

theorem extendPins_continuous : Continuous (extendPins σ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : m i ≠ 0
  · simp only [extendPins, dite_eq_left hi]
    exact continuous_apply _
  · simp only [extendPins, dite_eq_right hi]
    exact continuous_const

theorem extendPins_apply (y : Vec l) (i : Fin l) : extendPins σ y (σ i).val = y i := by
  simp [extendPins, (σ i).property]

def pinWeight {k : ℝ} (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) : Weight l :=
  ⟨fun i => k * m (σ i).val, fun i => mul_pos hk
    (lt_of_le_of_ne (hm _) (Ne.symm (σ i).property))⟩

variable [Fintype I] {k : ℝ} (w : Weight l)

theorem likelihood_pins (hw : ∀ i, w.val i = k * m (σ i).val)
    (y : Vec l) (φ : I → ℝ) :
    Denoise.likelihood w y (readPins σ φ) = likelihood m k (extendPins σ y) φ := by
  unfold Denoise.likelihood likelihood Surface.square
  congr 1
  rw [sum_onPins m _ (fun i hi => by simp [hi]),
    ← Equiv.sum_comp σ]
  simp only [Pi.sub_apply, extendPins_apply, readPins, hw, mul_assoc, ← Finset.mul_sum]
  ring

variable (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ)

/-- Lebesgue density on the true observation space, including its
Gaussian normalizing constant. -/
def pinDensity (k : ℝ) (y : Vec l) :=
  Posterior.normalizer w * convolution J h r L m k (extendPins σ y)

theorem pinDensity_pos (hl : 0 < L) (y : Vec l) :
    0 < pinDensity σ w J h r L k y :=
  mul_pos (Posterior.normalizer_pos w) (convolution_pos J h r L m k _ hl)

theorem density_balance (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (y : Vec l) (g : (I → ℝ) → ℝ) :
    (∫ φ, g φ * Posterior.density w (readPins σ φ) y ∂gibbsMeasure J h r (fun _ => L)) =
      e J h r L m k (extendPins σ y) g * pinDensity σ w J h r L k y := by
  have he (φ : I → ℝ) : g φ * Posterior.density w (readPins σ φ) y =
      Posterior.normalizer w * (likelihood m k (extendPins σ y) φ * g φ) := by
    rw [Posterior.density, likelihood_pins σ w hw]
    ring
  simp_rw [he]
  rw [integral_const_mul, pinDensity, bayes J h r L m k _ hl]
  have hp := (convolution_pos J h r L m k (extendPins σ y) hl).ne'
  field_simp

/-- Disintegration for arbitrary integrable joint tests. Here the first
step is Posterior.integrate_joint, proved from Posterior.joint_map. -/
theorem integrate_pins (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    {g : (I → ℝ) × Vec l → ℝ} (hg : Measurable g)
    (hi : Integrable (fun a => g (a.1, Posterior.observation w (readPins σ) a))
      ((gibbsMeasure J h r (fun _ => L)).prod (standard l))) :
    (∫ a, g (a.1, Posterior.observation w (readPins σ) a)
      ∂(gibbsMeasure J h r (fun _ => L)).prod (standard l)) =
    ∫ y, e J h r L m k (extendPins σ y) (fun φ => g (φ,y)) * pinDensity σ w J h r L k y := by
  have := isProbabilityMeasure_gibbsMeasure J h r (fun _ => L) (fun _ => hl)
  exact (Posterior.integrate_joint w (readPins_continuous σ).measurable hg hi).trans
    (integral_congr_ae (ae_of_all _ fun y =>
      density_balance σ w J h r L hl hw y (fun φ => g (φ,y))))

theorem pin_test (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    {g : Vec l → ℝ} (hg : Measurable g)
    (hi : Integrable (fun a => g (Posterior.observation w (readPins σ) a))
      ((gibbsMeasure J h r (fun _ => L)).prod (standard l))) :
    (∫ a, g (Posterior.observation w (readPins σ) a)
      ∂(gibbsMeasure J h r (fun _ => L)).prod (standard l)) =
      ∫ y, g y * pinDensity σ w J h r L k y := by
  refine (integrate_pins σ w J h r L hl hw (g := fun a => g a.2) (hg.comp measurable_snd)
    hi).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  have := posterior_prob J h r L m k (extendPins σ y) hl
  simp only [e, integral_const, probReal_univ, one_smul]

theorem pinDensity_one (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val) :
    (∫ y, pinDensity σ w J h r L k y) = 1 := by
  have := isProbabilityMeasure_gibbsMeasure J h r (fun _ => L) (fun _ => hl)
  have ht := pin_test σ w J h r L hl hw (g := fun _ => 1) measurable_const (integrable_const _)
  simpa only [one_mul, integral_const, probReal_univ, one_smul] using ht.symm

theorem pinDensity_integrable (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val) :
    Integrable (pinDensity σ w J h r L k) :=
  integrable_of_integral_eq_one (pinDensity_one σ w J h r L hl hw)

theorem pinDensity_continuous (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val) :
    Continuous (pinDensity σ w J h r L k) := by
  have := isProbabilityMeasure_gibbsMeasure J h r (fun _ => L) (fun _ => hl)
  have hφ (y : Vec l) : Continuous (fun φ => Denoise.likelihood w y (readPins σ φ)) := by
    unfold Denoise.likelihood readPins; fun_prop
  have hy (φ : I → ℝ) : Continuous (fun y => Denoise.likelihood w y (readPins σ φ)) := by
    unfold Denoise.likelihood; fun_prop
  unfold pinDensity convolution
  simp_rw [← likelihood_pins σ w hw]
  apply continuous_const.mul
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun y => (hφ y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun φ => ?_) (integrable_const _)
    (ae_of_all _ hy)
  rw [Real.norm_eq_abs, abs_of_pos (Denoise.likelihood_pos _ _ _)]
  exact Denoise.likelihood_le _ _ _

/-- The observation law on the l active coordinates, with its exact
Lebesgue density. This includes the case of an empty observed layer. -/
theorem noisy_map (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val) :
    ((gibbsMeasure J h r (fun _ => L)).prod (standard l)).map
      (Posterior.observation w (readPins σ)) =
    volume.withDensity (fun y => ENNReal.ofReal
      (Posterior.normalizer w * convolution J h r L m k (extendPins σ y))) := by
  let μ := gibbsMeasure J h r (fun _ => L)
  let ν := μ.prod (standard l)
  let Y := Posterior.observation w (readPins σ)
  have hY : Measurable Y := Posterior.observation_meas w (readPins_continuous σ).measurable
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J h r _ (fun _ => hl)
  have hd := pinDensity_integrable σ w J h r L hl hw
  change ν.map Y = volume.withDensity (fun y => ENNReal.ofReal (pinDensity σ w J h r L k y))
  ext s hs
  let g := s.indicator (fun _ => (1 : ℝ))
  have he : (fun a => g (Y a)) = (Y ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    funext a
    by_cases ha : Y a ∈ s <;> simp [g, ha]
  have hi : Integrable (fun a => g (Y a)) ν := by
    rw [he]
    exact (integrable_const _).indicator (hY hs)
  have ht : (∫ a, g (Y a) ∂ν) = ∫ y, g y * pinDensity σ w J h r L k y :=
    pin_test σ w J h r L hl hw (g := g) (measurable_const.indicator hs) hi
  have he' : (fun y => g y * pinDensity σ w J h r L k y) =
      s.indicator (pinDensity σ w J h r L k) := by
    funext y
    by_cases hy : y ∈ s <;> simp [g, hy]
  rw [he, integral_indicator (hY hs), setIntegral_const, smul_eq_mul, mul_one,
    he', integral_indicator hs] at ht
  rw [Measure.map_apply hY hs, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hd.integrableOn
      (ae_of_all _ fun y => (pinDensity_pos σ w J h r L hl y).le), ← ht, ofReal_measureReal]

section Risk

variable {F : (I → ℝ) → ℝ} {C M : ℝ}

/-- Joint squared error before substituting the noisy observation. -/
def pinError (k : ℝ) (F : (I → ℝ) → ℝ) (a : (I → ℝ) × Vec l) :=
  (F a.1 - e J h r L m k (extendPins σ a.2) F)^2

theorem pinError_measurable (hf : Measurable F) (est : Bounds J h r L m k F C) :
    Measurable (pinError σ J h r L k F) :=
  ((hf.comp measurable_fst).sub
    (est.lip.continuous.measurable.comp
      ((extendPins_continuous σ).measurable.comp measurable_snd))).pow_const 2

theorem pinError_integrable (hl : 0 < L) (hf : Measurable F)
    (hb : ∀ φ, |F φ| ≤ M) (est : Bounds J h r L m k F C) :
    Integrable (fun a => pinError σ J h r L k F (a.1, Posterior.observation w (readPins σ) a))
      ((gibbsMeasure J h r (fun _ => L)).prod (standard l)) := by
  have := isProbabilityMeasure_gibbsMeasure J h r (fun _ => L) (fun _ => hl)
  have hY := Posterior.observation_meas w (readPins_continuous σ).measurable
  refine Integrable.of_bound ((pinError_measurable σ J h r L hf est).comp
    (measurable_fst.prodMk hY)).aestronglyMeasurable ((M+M)^2) (ae_of_all _ fun a => ?_)
  rw [pinError, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (hb _) (e_bounded J h r L m k _ hl hb))) 2

/-- The conditional variance estimate integrated over the actual product
of the original Gibbs law and independent standard Gaussian noise. -/
theorem noisy_variance (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ M) (est : Bounds J h r L m k F C) :
    (∫ a, (F a.1 - e J h r L m k
        (extendPins σ (noisy w (readPins σ a.1) a.2)) F)^2
      ∂(gibbsMeasure J h r (fun _ => L)).prod (standard l)) ≤
        2 * Surface.square m (fun _ => C) / k := by
  let K := 2 * Surface.square m (fun _ => C) / k
  have he := integrate_pins σ w J h r L hl hw (pinError_measurable σ J h r L hf est)
    (pinError_integrable σ w J h r L hl hf hb est)
  refine he.trans_le ?_
  have hd := pinDensity_integrable σ w J h r L hl hw
  refine (integral_mono_of_nonneg ?_ (hd.const_mul K) ?_).trans_eq ?_
  · exact ae_of_all _ fun y => mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (pinDensity_pos σ w J h r L hl y).le
  · exact ae_of_all _ fun y => mul_le_mul_of_nonneg_right (est.variance (extendPins σ y))
      (pinDensity_pos σ w J h r L hl y).le
  · rw [integral_const_mul, pinDensity_one σ w J h r L hl hw, mul_one]

end Risk

section Conditional

variable {F : (I → ℝ) → ℝ} {C M : ℝ}

/-- The ratio used for de-noising agrees pointwise with the Gibbs
posterior. No choice of almost-everywhere version is needed here. -/
theorem e_eq_posterior (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ M) (y : Vec l) :
    e J h r L m k (extendPins σ y) F =
      Denoise.posterior M (Posterior.parameters
        (gibbsLaw J h r (fun _ => L) (fun _ => hl)) F (readPins σ) w) y := by
  let P := gibbsLaw J h r (fun _ => L) (fun _ => hl)
  have he := Posterior.posterior_balance (P := P) w (readPins_continuous σ).measurable
    hf (ae_of_all _ hb) y
  simp_rw [likelihood_pins σ w hw] at he
  rw [bayes J h r L m k _ hl, div_eq_iff (convolution_pos J h r L m k _ hl).ne',
    convolution]
  exact (integral_congr_ae (ae_of_all _ fun φ => mul_comm _ _)).trans he.symm

/-- Identification with conditional expectation on the original product
space. The observation sigma algebra sees exactly the noisy pins. -/
theorem e_condExp (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ M) :
    let ν := (gibbsMeasure J h r (fun _ => L)).prod (standard l)
    let Y := Posterior.observation w (readPins σ)
    (fun a => e J h r L m k (extendPins σ (Y a)) F) =ᵐ[ν]
      ν[fun a => F a.1 | MeasurableSpace.comap Y inferInstance] := by
  have ht := Posterior.condExp_true (P := gibbsLaw J h r (fun _ => L) (fun _ => hl))
    w (readPins_continuous σ).measurable hf (ae_of_all _ hb)
  refine Filter.EventuallyEq.trans ?_ ht
  exact ae_of_all _ fun a => e_eq_posterior σ w J h r L hl hw hf hb
    (Posterior.observation w (readPins σ) a)

/-- The same risk bound in the conditional-expectation formulation. -/
theorem noisy_condExp_variance (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ M) (est : Bounds J h r L m k F C) :
    let ν := (gibbsMeasure J h r (fun _ => L)).prod (standard l)
    let Y := Posterior.observation w (readPins σ)
    (∫ a, (F a.1 - ν[fun x => F x.1 | MeasurableSpace.comap Y inferInstance] a)^2 ∂ν)
      ≤ 2 * Surface.square m (fun _ => C) / k := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (noisy_variance σ w J h r L hl hw hf hb est)
  filter_upwards [e_condExp σ w J h r L hl hw hf hb] with a ha
  exact congrArg (fun t => (F a.1 - t)^2) ha.symm

end Conditional

section Decomposition
variable {F : (I → ℝ) → ℝ} {C M N : ℝ}

/-- Any second predictor H of the noisy observations incurs exactly
the posterior variance plus its squared distance to the noisy mean.
The second integral is against the explicit Lebesgue density, ready
for an estimate on observation fibres. -/
theorem noisy_decomposition (hl : 0 < L) (hw : ∀ i, w.val i = k * m (σ i).val)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ M) (est : Bounds J h r L m k F C)
    {H : Vec l → ℝ} (hh : Measurable H) (bh : ∀ y, |H y| ≤ N) :
    let ν := (gibbsMeasure J h r (fun _ => L)).prod (standard l)
    let Y := Posterior.observation w (readPins σ)
    let E := fun y => e J h r L m k (extendPins σ y) F
    (∫ a, (F a.1 - H (Y a))^2 ∂ν) = (∫ a, (F a.1 - E (Y a))^2 ∂ν) +
      ∫ y, (E y - H y)^2 * pinDensity σ w J h r L k y := by
  intro ν Y E
  let P := gibbsLaw J h r (fun _ => L) (fun _ => hl)
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (P.toMeasure.prod (standard l))
    infer_instance
  have hY : Measurable Y := Posterior.observation_meas w (readPins_continuous σ).measurable
  have hE : Measurable E := est.lip.continuous.measurable.comp (extendPins_continuous σ).measurable
  have bE (y) : |E y| ≤ M := e_bounded J h r L m k _ hl hb
  let g := fun y => E y - H y
  have hg : Measurable g := hE.sub hh
  have bg (y) : |g y| ≤ M + N := (abs_sub _ _).trans (add_le_add (bE y) (bh y))
  have orth : (∫ a, F a.1 * g (Y a) ∂ν) = ∫ a, E (Y a) * g (Y a) ∂ν := by
    refine (Posterior.tested (P := P) w (readPins_continuous σ).measurable hf (ae_of_all _ hb)
      hg bg).trans (integral_congr_ae (ae_of_all _ fun a => ?_))
    exact congrArg (· * g (Y a)) (e_eq_posterior σ w J h r L hl hw hf hb (Y a)).symm
  have hmul {f : (I → ℝ) × Vec l → ℝ} (hm : Measurable f) (b : ∀ a, |f a| ≤ M) :
      Integrable (fun a => f a * g (Y a)) ν := by
    have hi := Integrable.of_bound (μ := ν) hm.aestronglyMeasurable M
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact b a)
    exact hi.mul_bdd (hg.comp hY).aestronglyMeasurable (c := M+N)
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact bg _)
  have h₁ := hmul (f := fun a => F a.1) (hf.comp measurable_fst) (fun a => hb _)
  have h₂ := hmul (f := fun a => E (Y a)) (hE.comp hY) (fun a => bE _)
  have hsq : Integrable (fun a => (g (Y a))^2) ν := by
    refine Integrable.of_bound ((hg.comp hY).pow_const 2).aestronglyMeasurable
      ((M+N)^2) (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bg _) _
  have hvar : Integrable (fun a => (F a.1 - E (Y a))^2) ν :=
    pinError_integrable σ w J h r L hl hf hb est
  have he (a : (I → ℝ) × Vec l) : (F a.1 - H (Y a))^2 =
      ((F a.1 - E (Y a))^2 + (g (Y a))^2) + 2 * (F a.1 * g (Y a) - E (Y a) * g (Y a)) := by
    unfold g
    ring
  simp_rw [he]
  have htotal : Integrable (fun a => (F a.1 - E (Y a))^2 + (g (Y a))^2) ν := hvar.add hsq
  rw [integral_add htotal ((h₁.sub' h₂).const_mul _), integral_add hvar hsq,
    integral_const_mul, integral_sub h₁ h₂, orth, sub_self, mul_zero, add_zero]
  exact congrArg (_ + ·) (pin_test σ w J h r L hl hw (g := fun y => g y ^ 2)
    (hg.pow_const 2) hsq)

end Decomposition

end QuarticField.NoisyResponse
end
