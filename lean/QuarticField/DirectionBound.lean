-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalizePredictor
public import QuarticField.SoftHessian

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace QuarticField.Surface.DirectionBound
open PinGradient NoisyResponse LocalizePredictor

variable {I : Type} [Fintype I] {J : I → I → ℝ} {h r m y v g : I → ℝ}
  {L k D : ℝ} {F : (I → ℝ) → ℝ}

/-- Exact response for a signed variation of all the data, including
the covariance with the full linear statistic in the noisy field. -/
theorem posterior_deriv (J : I → I → ℝ) (h r : I → ℝ) (m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (hl : 0 < L) (hf : Measurable F) (hb : ∀ x, |F x| ≤ D) (t : ℝ) :
    HasDerivAt (fun s => NoisyResponse.e J h r L m k (Affine.move y v s) F)
      (PinGradient.cov (posterior J h r L m k (Affine.move y v t))
        (Laplace.M (direction m k v)) F) t := by
  simp only [NoisyResponse.e, posterior, source_move]
  rw [linear_cov (direction m k v) _ (coord_int J _ _ _ (fun _ => hl))
    (coord_mul_int J _ _ _ (fun _ => hl) hf hb)]
  exact PinGradient.response J (source h m k y) (Affine.move r m k) (fun _ => L)
    (direction m k v) (fun _ => hl) hf hb t

/-- The two masses in the summand are the sensitivity weight and the
observation weight. The i index comes from the envelope of F, while
the j index comes from the arbitrary signed direction v. -/
theorem directional_bound (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hb : ∀ x, |F x| ≤ D)
    (hf : CoordLip F (fun i => m i * g i)) (h y v : I → ℝ) (t : ℝ) :
    let P := penalized J r L m k
    let a := PinGradient.cov (posterior J h r L m k (Affine.move y v t))
      (Laplace.M (direction m k v)) F
    HasDerivAt (fun s => NoisyResponse.e J h r L m k (Affine.move y v s) F) a t ∧
    |a| ≤ k * ∑ i, ∑ j, m i * g i * P i j * m j * |v j| := by
  have he := posterior_deriv J h r m k y v hl hf.continuous.measurable hb t
  have he' := e_direction J h r L m k y v hl hf.continuous.measurable hb t
  have hg : CoordLip F (fun i => g i * m i) := by
    rw [show (fun i => g i * m i) = (fun i => m i * g i) from funext fun i => mul_comm _ _]
    exact hf
  refine ⟨he, ?_⟩
  rw [he.unique he']
  refine (finite_pairing spin hl sym nn hk hm hb hg h (Affine.move y v t) v).trans_eq ?_
  simp only [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] in
/-- Extend an observable from the pins of nonzero mass.
The values of g on zero-mass sites have no effect on the bound. -/
theorem lift_envelope {f : (Fixed m → ℝ) → ℝ}
    (hf : CoordLip f (fun i => m i.val * g i.val)) :
    CoordLip (onLayer m f) (fun i => m i * g i) := by
  intro x i t
  let z : Fixed m → ℝ := fun j => x j.val
  by_cases hi : m i = 0
  · have he : (fun j : Fixed m => Cut.addField x i t j.val) = z := by
      ext j
      have hn : j.val ≠ i := fun eq => j.property (eq.symm ▸ hi)
      simp [Cut.addField, z, hn]
    simp only [onLayer, he, hi, zero_mul]
    change |f z - f z| ≤ 0
    simp
  let s : Fixed m := ⟨i,hi⟩
  let _ : DecidableEq (Fixed m) := fun a b => Classical.propDecidable (a = b)
  have he : (fun j : Fixed m => Cut.addField x i t j.val) = Cut.addField z s t := by
    ext j
    have iff : j.val = i ↔ j = s := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [Cut.addField, iff, z]
  unfold onLayer
  rw [he]
  exact hf z s t

theorem pins_direction (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    {f : (Fixed m → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ D)
    (hf : CoordLip f (fun i => m i.val * g i.val)) (h y v : I → ℝ) (t : ℝ) :
    let E := fun s => NoisyResponse.e J h r L m k (Affine.move y v s) (onLayer m f)
    HasDerivAt E (deriv E t) t ∧
      |deriv E t| ≤ k * ∑ i, ∑ j, m i * g i * penalized J r L m k i j * m j * |v j| := by
  obtain ⟨he,ha⟩ := directional_bound (F := onLayer m f) (r := r) spin hl sym nn hk hm
    (fun _ => hb _) (lift_envelope hf) h y v t
  intro E
  have eq := he.deriv
  unfold E
  rw [eq]
  exact ⟨he,ha⟩

/-- The directional premise used in the Hilbert-space localization, now
for the pin observable. The pairing identity represents k Gₖ on the
weighted coordinates and imposes no normalization at sites of zero mass. -/
theorem pins_test_direction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (spin : Inputs.SpinInequalities) (hl : 0 < L) (sym : ∀ i j, J i j = J j i)
    (nn : ∀ i j, 0 ≤ J i j) (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (U : H →ₗ[ℝ] (I → ℝ)) (absVec : H → H) (G : H →L[ℝ] H) (z : H)
    (habs : ∀ x i, U (absVec x) i = |U x i|)
    (hG : ∀ x, ⟪z,G x⟫ = ∑ i, m i * U z i *
      act m (fun i j => k * penalized J r L m k i j) (U x) i)
    {f : (Fixed m → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ D)
    (hf : CoordLip f (fun i => m i.val * U z i.val)) (h : I → ℝ)
    (x w : H) (t : ℝ) :
    ∃ a, HasDerivAt
      (fun s : ℝ => NoisyResponse.e J h r L m k (U (x + s • w)) (onLayer m f)) a t ∧
      |a| ≤ |⟪z,G (absVec w)⟫| := by
  have he (s : ℝ) : U (x + s • w) = Affine.move (U x) (U w) s := by
    ext i
    simp [Affine.move]
  obtain ⟨hd,hb'⟩ := pins_direction (r := r) spin hl sym nn hk hm hb hf h (U x) (U w) t
  simp only [he]
  refine ⟨_,hd,hb'.trans (le_trans (le_of_eq ?_) (le_abs_self _))⟩
  rw [hG, show U (absVec w) = (fun i => |U w i|) from funext (habs w)]
  simp only [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The starting datum is y and the full increment is v. -/
def lineCov (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (t : ℝ) : I → I → ℝ :=
  Laplace.cov (posterior J h r L m k (Affine.move y v t))

/-- B in the coupled difference equation, in the weighted coordinates.
The interval has length one. The endpoint at zero has zero measure. -/
def lineKernel (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (i j : I) : ℝ :=
  k * ∫ t in Ioc (0:ℝ) 1, lineCov J h r L m k y v t i j

theorem lineCov_symm (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (t : ℝ) (i j : I) :
    lineCov J h r L m k y v t i j = lineCov J h r L m k y v t j i :=
  NoisyResponse.cov_symm (posterior J h r L m k (Affine.move y v t))
    (fun φ => φ i) (fun φ => φ j)

theorem mean_deriv (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ) (y v : I → ℝ)
    (hl : 0 < L) (t : ℝ) (i : I) :
    HasDerivAt (fun s => Cut.spinMean (posterior J h r L m k (Affine.move y v s)) i)
      (∑ j, direction m k v j * lineCov J h r L m k y v t j i) t := by
  simpa only [lineCov, posterior, source_move, Laplace.row, Laplace.shifted] using
    Laplace.coordinate_deriv J (source h m k y) (Affine.move r m k)
      (fun _ => L) (direction m k v) (fun _ => hl) t i

/-- Genuine continuity of every covariance entry follows by differentiating
the first and second moments under the finite Gibbs measure. -/
theorem lineCov_continuous (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ) (y v : I → ℝ)
    (hl : 0 < L) (i j : I) :
    Continuous (fun t => lineCov J h r L m k y v t i j) := by
  have hc (a : I) : Continuous
      (fun t => Cut.spinMean (posterior J h r L m k (Affine.move y v t)) a) :=
    continuous_iff_continuousAt.mpr fun t => (mean_deriv J h r m k y v hl t a).continuousAt
  unfold lineCov Laplace.cov
  refine Continuous.sub ?_ ((hc i).mul (hc j))
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have ht := (Affine.response J (source h m k y) (Affine.move r m k) (fun _ => L)
    (direction m k v) 0 (fun _ => hl) (MvPolynomial.X i * MvPolynomial.X j) t).continuousAt
  simpa only [Affine.law, Laplace.stationary, map_mul, MvPolynomial.eval_X, posterior,
    source_move] using ht

private theorem unit_integral (x : ℝ) : (∫ _t in Ioc (0:ℝ) 1, x) = x := by
  rw [setIntegral_const, Real.volume_real_Ioc]
  norm_num

theorem lineKernel_symm (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (i j : I) :
    lineKernel J h r L m k y v i j = lineKernel J h r L m k y v j i := by
  unfold lineKernel
  exact congrArg (k * ·) (integral_congr_ae (ae_of_all _ fun t =>
    lineCov_symm J h r L m k y v t i j))

/-- Domination by the same zero-field two-point kernel on the entire
segment, independently of its endpoints and the external field. -/
theorem lineKernel_bounds (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (h r m y v : I → ℝ) (i j : I) :
    0 ≤ lineKernel J h r L m k y v i j ∧
      lineKernel J h r L m k y v i j ≤ k * penalized J r L m k i j := by
  have hp (t : ℝ) := posterior_cov J h r L m k (Affine.move y v t) spin hl sym nn i j
  have hint : IntegrableOn (fun t => lineCov J h r L m k y v t i j) (Ioc 0 1) :=
    (lineCov_continuous J h r m k y v hl i j).integrableOn_Ioc
  refine ⟨mul_nonneg hk.le (integral_nonneg fun t => (hp t).1),
    mul_le_mul_of_nonneg_left ?_ hk.le⟩
  exact (integral_mono hint (integrable_const (penalized J r L m k i j))
    (fun t => (hp t).2)).trans_eq (unit_integral _)

/-- The posterior mean increment is the m-weighted action on v
of k times the segment average of the posterior covariance. -/
theorem mean_increment (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ) (y v : I → ℝ)
    (hl : 0 < L) (i : I) :
    Cut.spinMean (posterior J h r L m k (y+v)) i -
      Cut.spinMean (posterior J h r L m k y) i =
      act m (lineKernel J h r L m k y v) v i := by
  have hc (j : I) : Continuous (fun t => direction m k v j * lineCov J h r L m k y v t j i) :=
    continuous_const.mul (lineCov_continuous J h r m k y v hl j i)
  have hsum : Continuous (fun t => ∑ j, direction m k v j * lineCov J h r L m k y v t j i) :=
    continuous_finsetSum _ (fun j _ => hc j)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => mean_deriv J h r m k y v hl t i)
    (hsum.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,
    show Affine.move y v 1 = y + v by ext; simp [Affine.move],
    show Affine.move y v 0 = y by ext; simp [Affine.move]] at hft
  rw [← hft, integral_finsetSum _ (fun j _ => (hc j).integrableOn_Ioc)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, lineKernel_symm J h r L m k y v i j]
  unfold lineKernel direction
  ring

/-- The weighted gradient of the log density divided by k. No division
by a site mass is needed, including on the unused coordinates. -/
def drift (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (y : I → ℝ) (i : I) := Cut.spinMean (posterior J h r L m k y) i - y i

theorem drift_score (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ) (y v : I → ℝ)
    (hl : 0 < L) :
    HasDerivAt (fun t => Real.log (convolution J h r L m k (Affine.move y v t)))
      (k * ∑ i, m i * v i * drift J h r L m k y i) 0 := by
  have hd := (neg_log_deriv J h r L m k y v hl 0).neg
  rw [show -(fun u => -Real.log (convolution J h r L m k (Affine.move y v u))) =
      (fun u => Real.log (convolution J h r L m k (Affine.move y v u))) by
        funext u; simp,
    show Affine.move y v 0 = y by ext; simp [Affine.move]] at hd
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun φ => direction m k v i * φ i) (posterior J h r L m k y) :=
    (coord_int J _ _ _ (fun _ => hl) i).const_mul _
  have hav : Laplace.average J (source h m k y) (Affine.move r m k)
      (fun _ => L) (direction m k v) 0 =
      ∑ i, direction m k v i * Cut.spinMean (posterior J h r L m k y) i := by
    rw [Laplace.average, Laplace.shifted,
      show Affine.move (source h m k y) (direction m k v) 0 = source h m k y by
        ext; simp [Affine.move]]
    change (∫ φ, ∑ i, direction m k v i * φ i ∂posterior J h r L m k y) = _
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  refine hd.congr_deriv ?_
  rw [hav, neg_sub, Laplace.M, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold direction drift; ring

/-- The difference of the two normalized scores is exactly -(Id-B)v. -/
theorem drift_increment (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ)
    (y v : I → ℝ) (hl : 0 < L) :
    drift J h r L m k (y+v) - drift J h r L m k y =
      -(v - act m (lineKernel J h r L m k y v) v) := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, drift]
  rw [← mean_increment J h r m k y v hl]
  ring

/-- The quadratic form of B is the integral of the actual posterior
covariance forms times k. The test vector w need not be the displacement v. -/
theorem lineKernel_form (J : I → I → ℝ) (h r m : I → ℝ) (k : ℝ)
    (y v w : I → ℝ) (hl : 0 < L) :
    form m (lineKernel J h r L m k y v) w =
      k * ∫ t in Ioc (0:ℝ) 1, form m (lineCov J h r L m k y v t) w := by
  have hc (i j : I) : Continuous (fun t : ℝ =>
      m i * m j * (lineCov J h r L m k y v t i j * w i * w j)) :=
    continuous_const.mul (((lineCov_continuous J h r m k y v hl i j).mul
      continuous_const).mul continuous_const)
  unfold form
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ fun j _ => hc i j).integrableOn_Ioc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hc i j).integrableOn_Ioc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const, integral_mul_const, lineKernel]
  ring

variable {Λ : Type*} {b : Λ → Fixed m → ℝ} {a d A : ℝ}

/-- Coercivity of the averaged normalized Hessian on the whole fibre.
The same cover, row estimate and mass threshold hold along the segment.
The endpoints can be arbitrary, even when v is not a fibre direction. -/
theorem lineKernel_coercive
    (cover : SoftHessian.Cover m (penalized J r L m k) k a d b)
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k) (h y v w : I → ℝ) (hw : SoftHessian.Fibre m b w) :
    d*a/8 * square m w ≤ square m w - form m (lineKernel J h r L m k y v) w := by
  let f := fun t => form m (lineCov J h r L m k y v t) w
  have hp (t : ℝ) : d*a/8 * square m w ≤ square m w - k * f t := by
    have H := cover.coercive h (Affine.move y v t) spin hl sym nn hk hm ha hd hr large hw
    rw [NoisyResponse.hessian _ _ _ _ _ _ _ _ hl] at H
    apply le_of_mul_le_mul_left _ hk
    unfold f lineCov
    linarith only [H]
  have cont : Continuous f := by
    unfold f form
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (((lineCov_continuous J h r m k y v hl i j).mul
      continuous_const).mul continuous_const)
  have hint : IntegrableOn (fun t => k * f t) (Ioc (0:ℝ) 1) :=
    (continuous_const.mul cont).integrableOn_Ioc
  have hcomp := integral_mono (integrable_const (d*a/8 * square m w))
    ((integrable_const (square m w)).sub hint) hp
  change (∫ _t in Ioc (0:ℝ) 1, d*a/8 * square m w) ≤
    ∫ t in Ioc (0:ℝ) 1, square m w - k * f t at hcomp
  rw [unit_integral, integral_sub (integrable_const _) hint, unit_integral,
    integral_const_mul] at hcomp
  rw [lineKernel_form J h r m k y v w hl]
  exact hcomp

section Weighted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H →ₗ[ℝ] (I → ℝ)} {Q W : H →L[ℝ] H} {B : ℝ → H →L[ℝ] H}
  {K : ℝ → I → I → ℝ} {Y V : ℝ → I → ℝ}

/-- Coordinates for a family of weighted operators.
The action is specified on rows of nonzero mass. -/
structure Represents (m : I → ℝ) (U : H →ₗ[ℝ] (I → ℝ))
    (B : ℝ → H →L[ℝ] H) (K : ℝ → I → I → ℝ) : Prop where
  inner : ∀ x z, ⟪x,z⟫ = ∑ i, m i * U x i * U z i
  action : ∀ t > 0, ∀ x i, m i ≠ 0 → U (B t x) i = act m (K t) (U x) i

theorem Represents.square_eq (rep : Represents m U B K) (x : H) :
    square m (U x) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rep.inner]
  simp only [square, sq, mul_assoc]

theorem Represents.form_eq (rep : Represents m U B K) {t : ℝ} (ht : 0 < t) (x : H) :
    form m (K t) (U x) = ⟪x,B t x⟫ := by
  rw [rep.inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : m i = 0
  · simp [hi]
  rw [rep.action t ht x i hi, act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The segment may vary arbitrarily with time. The same gain supplies
the required Hilbert-space inequality on the projected range. -/
theorem coupled_fibre
    (rep : Represents m U B (fun t => lineKernel J h r L m k (Y t) (V t)))
    (proj : ∀ x, Q (Q x) = Q x) (hs : ∀ x z, ⟪x,Q z⟫ = ⟪Q x,z⟫)
    (range : ∀ x, Q x = x → SoftHessian.Fibre m b (U x))
    (cover : SoftHessian.Cover m (penalized J r L m k) k a d b)
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k) :
    CoupledDrift.Fibre Q B (d*a/8) := by
  refine ⟨by positivity,proj,hs,?_⟩
  intro t ht x hx
  change d*a/8 * ‖x‖ ^ 2 ≤ ⟪x,x - B t x⟫
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← rep.form_eq ht, ← rep.square_eq]
  exact lineKernel_coercive cover spin hl sym nn hk hm ha hd hr large h (Y t) (V t) (U x)
    (range x hx)

/-- Restricting to actual pins eliminates zero rows before Schur's test.
The row and cutoff moment on the dominating kernel are only needed there. -/
theorem coupled_cutoff {w : I → ℝ} {M : ℝ}
    (rep : Represents m U B (fun t => lineKernel J h r L m k (Y t) (V t)))
    (hcomm : Commute Q W) (hw : ∀ x i, m i ≠ 0 → U (W x) i = w i * U x i)
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hM : 0 ≤ M)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : A ≤ Real.sqrt k)
    (hmoment : ∀ i, m i ≠ 0 → row m (second w (fun x y => k * penalized J r L m k x y)) i
      ≤ M * k ^ (-(2/3 : ℝ))) :
    CoupledDrift.CutoffBounds Q W B (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ)))
      (M * k ^ (-(2/3 : ℝ))) := by
  let G := fun x y => k * penalized J r L m k x y
  let U' : H →ₗ[ℝ] (Fixed m → ℝ) :=
    { toFun := fun x => onPins m (U x)
      map_add' := by intro x z; ext i; simp [onPins]
      map_smul' := by intro a x; ext i; simp [onPins] }
  refine CoupledDrift.CutoffBounds.of_schur (m := onPins m m) (G := onPairs m G)
    (w := onPins m w) hcomm hk hM U' (fun x => ?_) (fun x => ?_)
    (fun i => hm i.val) (fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
  · exact (square_onPins m (U x)).symm.trans (rep.square_eq x)
  · exact funext fun i => hw x i.val i.property
  · exact congrArg (k * ·) (pair_symm J (Affine.move r m k) L i.val j.val)
  · rw [← row_onPins]
    have hrow := (hr i.val i.property).trans (row_two k hk large)
    calc
      _ = k * row m (penalized J r L m k) i.val := by
        rw [row, row, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold G; ring
      _ ≤ k * (2/k) := mul_le_mul_of_nonneg_left hrow hk.le
      _ = _ := by field_simp
  · exact (row_onPins m (second w G) i).symm.trans_le (hmoment i.val i.property)
  · intro t ht
    refine ⟨onPairs m (lineKernel J h r L m k (Y t) (V t)),fun i j => ?_,fun x => ?_⟩
    · have he := lineKernel_bounds spin hl sym nn hk h r m (Y t) (V t) i.val j.val
      exact (abs_of_nonneg he.1).trans_le he.2
    · funext i
      refine (rep.action t ht x i.val i.property).trans ?_
      exact sum_onPins m (fun j => m j * lineKernel J h r L m k (Y t) (V t) i.val j * U x j)
        (fun j hj => by simp [hj])

end Weighted

end QuarticField.Surface.DirectionBound
end
