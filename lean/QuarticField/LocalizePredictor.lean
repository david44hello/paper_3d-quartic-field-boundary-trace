-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CoupledDrift
public import QuarticField.NoisyResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace Topology
namespace QuarticField.Surface.LocalizePredictor
open CoupledDrift

variable {H Z Ω Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  {Q W G : H →L[ℝ] H} {J : H → H} {g : H} {e : H → ℝ}
  {c k L M A D C F : ℝ}

/-- Pointwise data before Langevin averaging. The derivative bound
for the noisy observable uses a norm-preserving map J commuting with W. -/
structure TestData (Q W G : H →L[ℝ] H) (J : H → H) (g : H) (e : H → ℝ)
    (k L M F : ℝ) : Prop where
  positive : 0 < k
  major : CutoffBounds Q W (fun _ => G) (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ)))
  norm_abs : ∀ x, ‖J x‖ = ‖x‖
  cutoff_abs : ∀ x, W (J x) = J (W x)
  symmetric : ∀ x y, ⟪x, W y⟫ = ⟪W x, y⟫
  support : W g = g
  bounded : ∀ y, |e y| ≤ F
  direction : ∀ y h : H, ∀ t : ℝ, ∃ a, HasDerivAt (fun s : ℝ => e (y + s • h)) a t ∧
    |a| ≤ |⟪g, G (J h)⟫|

theorem TestData.increment (test : TestData Q W G J g e k L M F) (x y : H) :
    |e x - e y| ≤ |⟪g, G (J (x-y))⟫| := by
  have h := Laplace.increment (t := 1) (f := fun s : ℝ => e (y + s • (x-y)))
    (C := |⟪g, G (J (x-y))⟫|) fun u _ => test.direction y (x-y) u
  simpa [add_comm y] using h

theorem TestData.ordinary (test : TestData Q W G J g e k L M F) (x y : H) :
    |e x - e y| ≤ 2 * ‖g‖ * ‖x-y‖ := by
  have hi (z : H) : |⟪g,z⟫| ≤ ‖g‖ * ‖z‖ := by
    refine abs_le.mpr ⟨?_, real_inner_le_norm g z⟩
    have h := real_inner_le_norm g (-z)
    rw [inner_neg_right, norm_neg] at h
    exact neg_le.mp h
  refine (test.increment x y).trans ((hi _).trans ?_)
  have h := G.le_of_opNorm_le (test.major.kernel 1 one_pos) (J (x-y))
  rw [test.norm_abs] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg g)).trans_eq (by ring)

private theorem lipschitz_of_bound {V : Type*} [NormedAddCommGroup V] {f : V → ℝ}
    (h : ∀ x y, |f x - f y| ≤ A * ‖x-y‖) : LipschitzWith A.toNNReal f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal A) (norm_nonneg _))

theorem TestData.cont (test : TestData Q W G J g e k L M F) : Continuous e :=
  (lipschitz_of_bound test.ordinary).continuous

def ordinaryFactor (c : ℝ) (g : H) := 2 * ‖g‖ * totalFactor c

def distantFactor (c L M : ℝ) (g : H) := ‖g‖ * imageFactor c L M

/-- Both bounds at a fixed time, along one realization of the common
noise. Only the second needs a displacement invisible to the cutoff. -/
theorem TestData.pathwise (test : TestData Q W G J g e k L M F)
    {x y : H} {u u' : ℝ → H} {B : ℝ → H →L[ℝ] H}
    (fib : Fibre Q B c)
    (ops : CutoffBounds Q W B (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))))
    (diff : Difference Q B (x-y) (fun s => u s - u' s)) (t : ℝ) (ht : 0 ≤ t) :
    |e (x + u t) - e (y + u' t)| ≤ ordinaryFactor c g * ‖x-y‖ ∧
    (W (x-y) = 0 → |e (x + u t) - e (y + u' t)| ≤
      distantFactor c L M g * k ^ (-(2/3 : ℝ)) * ‖x-y‖) := by
  have he : x + u t - (y + u' t) = (u t - u' t) + (x-y) := by abel
  constructor
  · refine (test.ordinary _ _).trans ?_
    rw [he, ordinaryFactor, mul_assoc (2 * ‖g‖)]
    exact mul_le_mul_of_nonneg_left (diff.total_bound fib ops.kernel t ht) (by positivity)
  · intro far
    have hW (z : H) : ⟪g,(W^2) z⟫ = ⟪g,z⟫ := by
      rw [pow_two]
      change ⟪g,W (W z)⟫ = _
      rw [test.symmetric, test.support, test.symmetric, test.support]
    have h := tested_bound fib diff test.positive ops far test.major J test.norm_abs
      test.cutoff_abs g t ht
    rw [hW] at h
    refine (test.increment _ _).trans ?_
    rw [he]
    exact h.trans_eq (by unfold distantFactor; ring)

private theorem integral_bound [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (C := C) (f := f) (μ := μ)
      (by simpa only [Real.norm_eq_abs] using h))

private theorem integral_gap [IsProbabilityMeasure μ] {f h : Ω → ℝ}
    (hf : Integrable f μ) (hh : Integrable h μ) (gap : ∀ᵐ x ∂μ, |f x - h x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, h x ∂μ| ≤ C := by
  rw [← integral_sub hf hh]
  exact integral_bound gap

/-- Quantitative conclusions used after passing to equilibrium. The
parameter D excludes the explicit power of k. -/
structure Estimates (ι : Z → H) (W : H →L[ℝ] H) (p : Z → ℝ) (k F A D : ℝ) : Prop where
  positive : 0 < k
  nonneg : 0 ≤ A
  bounded : ∀ z, |p z| ≤ F
  ordinary : ∀ z z', |p z - p z'| ≤ A * ‖z - z'‖
  distant : ∀ z z', W (ι z - ι z') = 0 →
    |p z - p z'| ≤ D * k ^ (-(2/3 : ℝ)) * ‖z - z'‖

section Equilibrium
variable [MeasurableSpace H] {ι : Z → H} {law : Z → Measure H}

/-- Existence of a synchronous pair for each pair of patch data. The
time-dependent kernel may depend on both data and the noise realization.
There are no estimates here on test increments or stationary predictors. -/
def Synchronous (μ : Measure Ω) (law : Z → Measure H) (ι : Z → H)
    (Q W : H →L[ℝ] H) (c k L M : ℝ) : Prop :=
  ∀ z z' : Z, ∃ u u' : ℝ → Ω → H,
    Equilibrates μ (law z) u ∧ Equilibrates μ (law z') u' ∧
    ∀ᵐ ω ∂μ, ∃ B : ℝ → H →L[ℝ] H, Fibre Q B c ∧
      CutoffBounds Q W B (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) ∧
      Difference Q B (ι z - ι z') (fun t => u t ω - u' t ω)

variable [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ H] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] in
theorem Equilibrates.shifted {u : ℝ → Ω → H} {z : Z}
    (hu : Equilibrates μ (law z) u) (ι : Z → H)
    (he : Continuous e) (hb : ∀ x, |e x| ≤ F) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => e (ι z + u t ω)) μ) ∧
    Tendsto (fun t : ℝ => ∫ ω, e (ι z + u t ω) ∂μ) atTop (𝓝 (predictor law ι e z)) := by
  have h : Continuous (fun x => e (ι z + x)) := he.comp (continuous_const.add continuous_id)
  refine ⟨fun t ht => Integrable.of_bound (h.comp_aestronglyMeasurable (hu.measurable t ht))
    F (ae_of_all _ fun ω => ?_), hu.limit _ h ⟨F,fun _ => hb _⟩⟩
  rw [Real.norm_eq_abs]
  exact hb _

omit [InnerProductSpace ℝ H] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] in
/-- Integrate on the same noise space before taking the two marginal
limits. No joint convergence or stationary coupling is needed. -/
theorem equilibrium_gap {z z' : Z} {u u' : ℝ → Ω → H}
    (hu : Equilibrates μ (law z) u) (hv : Equilibrates μ (law z') u')
    (he : Continuous e) (hb : ∀ x, |e x| ≤ F)
    (gap : ∀ t : ℝ, 0 ≤ t → ∀ᵐ ω ∂μ,
      |e (ι z + u t ω) - e (ι z' + u' t ω)| ≤ C) :
    |predictor law ι e z - predictor law ι e z'| ≤ C := by
  obtain ⟨hi,hlim⟩ := hu.shifted ι he hb
  obtain ⟨hi',hlim'⟩ := hv.shifted ι he hb
  refine le_of_tendsto (hlim.sub hlim').abs ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact integral_gap (hi t ht) (hi' t ht) (gap t ht)

omit [InnerProductSpace ℝ Z] in
theorem predictor_estimates [∀ z, IsProbabilityMeasure (law z)]
    (test : TestData Q W G J g e k L M F) (hi : Isometry ι)
    (couple : Synchronous μ law ι Q W c k L M) :
    Estimates ι W (predictor law ι e) k F (ordinaryFactor c g) (distantFactor c L M g) := by
  have norm_eq (z z' : Z) : ‖ι z - ι z'‖ = ‖z - z'‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hi.dist_eq]
  have hc : 0 < c := by
    obtain ⟨_,_,_,_,h⟩ := couple 0 0
    obtain ⟨_,_,fib,_,_⟩ := h.exists
    exact fib.positive
  refine ⟨test.positive,by unfold ordinaryFactor totalFactor; positivity,
    fun z => integral_bound (ae_of_all _ fun _ => test.bounded _),?_,?_⟩
  · intro z z'
    obtain ⟨u,u',hu,hv,hpath⟩ := couple z z'
    refine equilibrium_gap hu hv test.cont test.bounded fun t ht => ?_
    filter_upwards [hpath] with ω hω
    obtain ⟨B,hfib,hops,hd⟩ := hω
    rw [← norm_eq z z']
    exact (test.pathwise (u := fun s => u s ω) (u' := fun s => u' s ω) hfib hops hd t ht).1
  · intro z z' hfar
    obtain ⟨u,u',hu,hv,hpath⟩ := couple z z'
    refine equilibrium_gap hu hv test.cont test.bounded fun t ht => ?_
    filter_upwards [hpath] with ω hω
    obtain ⟨B,hfib,hops,hd⟩ := hω
    rw [← norm_eq z z']
    exact (test.pathwise (u := fun s => u s ω) (u' := fun s => u' s ω) hfib hops hd t ht).2 hfar

end Equilibrium

variable {ι : Z → H} {p : Z → ℝ} {P : Z →L[ℝ] Z}

/-- An orthogonal projection preserving the cutoff after embedding.
The concrete coordinate mask is one such projection. -/
structure Retains (ι : Z → H) (W : H →L[ℝ] H) (P : Z →L[ℝ] Z) : Prop where
  project : ∀ z, P (P z) = P z
  symmetric : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫
  keep : ∀ z, W (ι (P z)) = W (ι z)

theorem Retains.parts (ret : Retains ι W P) (z : Z) :
    ‖P z‖ ^ 2 + ‖z - P z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h := ret.symmetric z (P z)
  rw [ret.project, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, h]
  ring

theorem Retains.contract (ret : Retains ι W P) (z : Z) : ‖P z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (ret.parts z))

omit [InnerProductSpace ℝ Z] in
theorem Estimates.cont (est : Estimates ι W p k F A D) : Continuous p :=
  (lipschitz_of_bound est.ordinary).continuous

theorem Estimates.discard_point (est : Estimates ι W p k F A D) (ret : Retains ι W P) (z : Z) :
    (p z - p (P z)) ^ 2 ≤ (D * k ^ (-(2/3 : ℝ))) ^ 2 * ‖z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (est.distant z (P z)
    (by rw [map_sub, ret.keep, sub_self])) 2
  rw [sq_abs, mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (ret.parts z)) (sq_nonneg _))

/-- Mean-square cost of applying a projection satisfying Retains.
The second moment bound is for the original input vector. -/
theorem Estimates.discard_mse (est : Estimates ι W p k F A D) (ret : Retains ι W P)
    {Y : Ω → Z} (hy : AEStronglyMeasurable Y μ)
    (hi : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (hm : (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ≤ C * k) :
    Integrable (fun ω => (p (Y ω) - p (P (Y ω)))^2) μ ∧
    (∫ ω, (p (Y ω) - p (P (Y ω)))^2 ∂μ) ≤ D^2 * C * k ^ (-(1/3 : ℝ)) := by
  let b := D * k ^ (-(2/3 : ℝ))
  have hh : ∀ᵐ ω ∂μ, (p (Y ω) - p (P (Y ω)))^2 ≤ b^2 * ‖Y ω‖ ^ 2 :=
    ae_of_all _ fun ω => est.discard_point ret (Y ω)
  have hj : Integrable (fun ω => (p (Y ω) - p (P (Y ω)))^2) μ := by
    refine (hi.const_mul (b^2)).mono' (((est.cont.comp_aestronglyMeasurable hy).sub
      (est.cont.comp_aestronglyMeasurable (P.continuous.comp_aestronglyMeasurable hy))).pow 2) ?_
    filter_upwards [hh] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h
  refine ⟨hj,(integral_mono_ae hj (hi.const_mul (b^2)) hh).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg b)).trans_eq ?_
  have he : (k ^ (-(2/3 : ℝ))) ^ 2 * k = k ^ (-(1/3 : ℝ)) := by
    rw [← Real.rpow_mul_natCast est.positive.le, ← Real.rpow_add_one est.positive.ne']
    norm_num
  unfold b
  rw [mul_pow]
  calc
    _ = D^2 * C * ((k ^ (-(2/3 : ℝ))) ^ 2 * k) := by ring
    _ = _ := by rw [he]

/-- Integrate the observable after applying the linear map P
to the sum of the datum and the noise. -/
def averaged (ν : Measure Ξ) (noise : Ξ → Z) (P : Z →L[ℝ] Z) (p : Z → ℝ) (z : Z) :=
  ∫ ξ, p (P (z + noise ξ)) ∂ν

variable {noise : Ξ → Z} [IsProbabilityMeasure ν]

theorem Estimates.noisy_integrable (est : Estimates ι W p k F A D)
    (hnoise : AEStronglyMeasurable noise ν) (P : Z →L[ℝ] Z) (z : Z) :
    Integrable (fun ξ => p (P (z + noise ξ))) ν := by
  have h : Continuous (fun u => p (P (z + u))) :=
    est.cont.comp (P.continuous.comp (continuous_const.add continuous_id))
  exact Integrable.of_bound (h.comp_aestronglyMeasurable hnoise) F
    (ae_of_all _ fun ξ => (Real.norm_eq_abs _).trans_le (est.bounded _))

/-- The bound is in the norm of the retained difference alone. Hence
the averaged predictor factors through P, with the original Lipschitz constant. -/
theorem Estimates.average_bounds (est : Estimates ι W p k F A D)
    (ret : Retains ι W P) (hnoise : AEStronglyMeasurable noise ν) :
    (∀ z, |averaged ν noise P p z| ≤ F) ∧
    (∀ x y, |averaged ν noise P p x - averaged ν noise P p y| ≤ A * ‖P (x-y)‖) ∧
    LipschitzWith A.toNNReal (averaged ν noise P p) := by
  have h (x y : Z) : |averaged ν noise P p x - averaged ν noise P p y| ≤ A * ‖P (x-y)‖ := by
    refine integral_gap (est.noisy_integrable hnoise P x) (est.noisy_integrable hnoise P y)
      (ae_of_all _ fun ξ => ?_)
    refine (est.ordinary _ _).trans_eq ?_
    rw [← map_sub, add_sub_add_right_eq_sub]
  exact ⟨fun z => integral_bound (ae_of_all _ fun _ => est.bounded _),h,
    lipschitz_of_bound fun x y => (h x y).trans
      (mul_le_mul_of_nonneg_left (ret.contract _) est.nonneg)⟩

/-- A linear lift with a weighted squared-norm identity after projection.
The maximum-norm bound uses the square root of the sum of the nonnegative
weights. In the patch application the weights are patch masses. -/
theorem Estimates.average_coordinates (est : Estimates ι W p k F A D)
    (ret : Retains ι W P) (hnoise : AEStronglyMeasurable noise ν)
    {I : Type*} [Fintype I] (lift : (I → ℝ) →ₗ[ℝ] Z) {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hcoord : ∀ x, ‖P (lift x)‖ ^ 2 = ∑ i, m i * (x i)^2) :
    (∀ x, |averaged ν noise P p (lift x)| ≤ F) ∧
    LipschitzWith (A * Real.sqrt (∑ i, m i)).toNNReal (averaged ν noise P p ∘ lift) := by
  obtain ⟨hb,hl,_⟩ := est.average_bounds ret hnoise
  have h (x : I → ℝ) : ‖P (lift x)‖ ≤ Real.sqrt (∑ i, m i) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hcoord, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hm i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i)
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    rwa [Real.norm_eq_abs, sq_abs] at hh
  refine ⟨fun _ => hb _,lipschitz_of_bound fun x y => (hl (lift x) (lift y)).trans ?_⟩
  rw [← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) est.nonneg

/-- Jensen at one clean vector, with no assumption on the form of
the independent noise law. -/
theorem Estimates.average_jensen (est : Estimates ι W p k F A D)
    (hnoise : AEStronglyMeasurable noise ν) (P : Z →L[ℝ] Z) (z : Z) (a : ℝ) :
    (a - averaged ν noise P p z)^2 ≤ ∫ ξ, (a - p (P (z + noise ξ)))^2 ∂ν := by
  let f := fun ξ => p (P (z + noise ξ))
  have hi : Integrable f ν := est.noisy_integrable hnoise P z
  have hj : Integrable (fun ξ => (a - f ξ)^2) ν := by
    have hmeas : AEStronglyMeasurable (fun ξ => a - f ξ) ν :=
      aestronglyMeasurable_const.sub hi.aestronglyMeasurable
    refine Integrable.of_bound (hmeas.pow 2) ((|a| + F)^2) (ae_of_all _ fun ξ => ?_)
    change ‖(a - f ξ)^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub a (f ξ)).trans
      (add_le_add le_rfl (est.bounded _))) _
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    ((integrable_const a).sub hi) hj
  change (∫ ξ, a - f ξ ∂ν)^2 ≤ _ at h
  rw [integral_sub (integrable_const a) hi, integral_const] at h
  simpa [averaged, f] using h

/-- The full noisy data before projection. The product measure supplies
independence between the clean observations and the added noise. -/
def noisy (X : Ω → Z) (noise : Ξ → Z) (q : Ω × Ξ) := X q.1 + noise q.2

variable [IsProbabilityMeasure μ] {X : Ω → Z} {f : Ω → ℝ}

omit [InnerProductSpace ℝ Z] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
private theorem noisy_measurable (hX : AEStronglyMeasurable X μ)
    (hnoise : AEStronglyMeasurable noise ν) :
    AEStronglyMeasurable (noisy X noise) (μ.prod ν) :=
  (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
    (hnoise.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- Pass from the old noisy risk to the retained, noise-averaged risk.
No bound on the old risk is built into this comparison. -/
theorem Estimates.average_mse (est : Estimates ι W p k F A D)
    (ret : Retains ι W P) (hnoise : AEStronglyMeasurable noise ν)
    (hX : AEStronglyMeasurable X μ) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun q => ‖noisy X noise q‖ ^ 2) (μ.prod ν))
    (hm : (∫ q, ‖noisy X noise q‖ ^ 2 ∂μ.prod ν) ≤ C * k)
    (hold : Integrable (fun q => (f q.1 - p (noisy X noise q))^2) (μ.prod ν)) :
    Integrable (fun ω => (f ω - averaged ν noise P p (X ω))^2) μ ∧
    (∫ ω, (f ω - averaged ν noise P p (X ω))^2 ∂μ) ≤
      2 * (∫ q, (f q.1 - p (noisy X noise q))^2 ∂μ.prod ν) +
        2 * (D^2 * C * k ^ (-(1/3 : ℝ))) := by
  have hy := noisy_measurable hX hnoise
  obtain ⟨hd,hd'⟩ := est.discard_mse ret hy hi hm
  let loss := fun q : Ω × Ξ => (f q.1 - p (P (noisy X noise q)))^2
  have hl : AEStronglyMeasurable loss (μ.prod ν) :=
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (est.cont.comp_aestronglyMeasurable (P.continuous.comp_aestronglyMeasurable hy))).pow 2
  have hpoint : ∀ᵐ q ∂μ.prod ν, loss q ≤ 2 * (f q.1 - p (noisy X noise q))^2 +
      2 * (p (noisy X noise q) - p (P (noisy X noise q)))^2 := by
    refine ae_of_all _ fun q => ?_
    unfold loss
    linarith only [sq_nonneg ((f q.1 - p (noisy X noise q)) -
      (p (noisy X noise q) - p (P (noisy X noise q))))]
  have hsum := (hold.const_mul 2).add (hd.const_mul 2)
  have hint : Integrable loss (μ.prod ν) := by
    refine hsum.mono' hl ?_
    filter_upwards [hpoint] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ loss q from sq_nonneg _)]
    exact hq
  have hj : ∀ᵐ ω ∂μ, (f ω - averaged ν noise P p (X ω))^2 ≤ ∫ ξ, loss (ω,ξ) ∂ν :=
    ae_of_all _ fun ω => est.average_jensen hnoise P (X ω) (f ω)
  have ha : Integrable (fun ω => (f ω - averaged ν noise P p (X ω))^2) μ := by
    have hc := (est.average_bounds ret hnoise).2.2.continuous
    refine hint.integral_prod_left.mono' ((hf.sub (hc.comp_aestronglyMeasurable hX)).pow 2) ?_
    filter_upwards [hj] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨ha,(integral_mono_ae ha hint.integral_prod_left hj).trans ?_⟩
  rw [← integral_prod loss hint]
  refine (integral_mono_ae hint hsum hpoint).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hold.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' zero_le_two)

/-- Applying the idempotent P to the clean input leaves the average unchanged. -/
theorem average_retained (ret : Retains ι W P) (ν : Measure Ξ) (noise : Ξ → Z)
    (p : Z → ℝ) (z : Z) : averaged ν noise P p (P z) = averaged ν noise P p z := by
  unfold averaged
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [map_add, ret.project]

/-- If the original noisy risk is at most E/k, the integrated Jensen
estimate has the same decay order as the cost of discarding patches. -/
theorem Estimates.average_rate (est : Estimates ι W p k F A D)
    (ret : Retains ι W P) (hnoise : AEStronglyMeasurable noise ν)
    (hX : AEStronglyMeasurable X μ) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun q => ‖noisy X noise q‖ ^ 2) (μ.prod ν))
    (hm : (∫ q, ‖noisy X noise q‖ ^ 2 ∂μ.prod ν) ≤ C * k)
    (hold : Integrable (fun q => (f q.1 - p (noisy X noise q))^2) (μ.prod ν))
    {E : ℝ} (hk : 1 ≤ k) (hE : 0 ≤ E)
    (hrisk : (∫ q, (f q.1 - p (noisy X noise q))^2 ∂μ.prod ν) ≤ E/k) :
    Integrable (fun ω => (f ω - averaged ν noise P p (X ω))^2) μ ∧
    (∫ ω, (f ω - averaged ν noise P p (X ω))^2 ∂μ) ≤
      (2*E + 2*D^2*C) * k ^ (-(1/3 : ℝ)) := by
  obtain ⟨hint,h⟩ := est.average_mse ret hnoise hX hf hi hm hold
  have hpow : E / k ≤ E * k ^ (-(1/3 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by norm_num)) hE
  exact ⟨hint,h.trans (by linarith only [hrisk,hpow])⟩

omit [IsProbabilityMeasure μ] in
/-- From synchronous solutions to the stationary and retained predictors.
Y is the noisy patch vector. Its probability space, the space used for
the synchronous paths and the retained noise space may all be different.
Neither predictor has any assumed Lipschitz bound. -/
theorem localize [MeasurableSpace H] {law : Z → Measure H} [∀ z, IsProbabilityMeasure (law z)]
    {Γ : Type*} [MeasurableSpace Γ] {μ₀ : Measure Γ} [IsProbabilityMeasure μ₀]
    (test : TestData Q W G J g e k L M F) (hi : Isometry ι)
    (couple : Synchronous μ₀ law ι Q W c k L M) (ret : Retains ι W P)
    {Y : Ω → Z} (hy : AEStronglyMeasurable Y μ)
    (hy₂ : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    (hm : (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ≤ C * k) (hnoise : AEStronglyMeasurable noise ν) :
    let p := predictor law ι e
    let a := averaged ν noise P p
    Estimates ι W p k F (ordinaryFactor c g) (distantFactor c L M g) ∧
    Integrable (fun ω => (p (Y ω) - p (P (Y ω)))^2) μ ∧
    (∫ ω, (p (Y ω) - p (P (Y ω)))^2 ∂μ) ≤
      (distantFactor c L M g)^2 * C * k ^ (-(1/3 : ℝ)) ∧
    (∀ z, a (P z) = a z) ∧ (∀ z, |a z| ≤ F) ∧
    (∀ x y, |a x - a y| ≤ ordinaryFactor c g * ‖P (x-y)‖) ∧
    LipschitzWith (ordinaryFactor c g).toNNReal a := by
  have est := predictor_estimates test hi couple
  obtain ⟨hdisc,hcost⟩ := est.discard_mse ret hy hy₂ hm
  exact ⟨est,hdisc,hcost,average_retained ret ν noise _,est.average_bounds ret hnoise⟩

section Finite
open PinGradient NoisyResponse
variable {I : Type} [Fintype I] {K : I → I → ℝ} {h r m b : I → ℝ} {l : ℝ}
  {φ : (I → ℝ) → ℝ}

/-- The original observable may depend on the entire spin vector. Its
coordinate sensitivity envelope b is allowed to vanish off the patch of
interest. The bound keeps all the entries of the majorizing kernel. -/
theorem finite_gradient (spin : Inputs.SpinInequalities) (hl : 0 < l)
    (sym : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (hk : 0 < k) (hb : ∀ x, |φ x| ≤ F) (hlip : CoordLip φ (fun j => b j * m j))
    (h y : I → ℝ) (i : I) :
    |NoisyResponse.gradient K h r l m k y φ i| ≤
      k * ∑ j, b j * m j * penalized K r l m k j i := by
  rw [NoisyResponse.gradient, abs_mul, abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (cov_le_row K (source h m k y) (Affine.move r m k) (fun _ => l)
    nn (fun _ => hl) hlip.continuous.measurable hb hlip i).trans ?_
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (posterior_cov K h r l m k y spin hl sym nn j i).2
      (hlip.nonneg j)

theorem finite_pairing (spin : Inputs.SpinInequalities) (hl : 0 < l)
    (sym : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ x, |φ x| ≤ F) (hlip : CoordLip φ (fun j => b j * m j))
    (h y v : I → ℝ) :
    |∑ i, m i * v i * NoisyResponse.gradient K h r l m k y φ i| ≤
      ∑ j, m j * b j * act m (fun i j => k * penalized K r l m k i j) (fun i => |v i|) j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, m i * |v i| * (k * ∑ j, b j * m j * penalized K r l m k j i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left (finite_gradient spin hl sym nn hk hb hlip h y i)
        (mul_nonneg (hm i) (abs_nonneg _))
    _ = _ := by
      simp only [act, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Instantiate the test using the finite Gibbs posterior. U reads the
weighted coordinates. The pairing identity specifies the action of k Gₖ
only in the weighted inner product, so zero-mass sites cause no division. -/
theorem TestData.of_posterior (spin : Inputs.SpinInequalities) (hl : 0 < l)
    (sym : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (major : CutoffBounds Q W (fun _ => G) (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))))
    (hn : ∀ x, ‖J x‖ = ‖x‖) (hw : ∀ x, W (J x) = J (W x))
    (hsym : ∀ x y, ⟪x,W y⟫ = ⟪W x,y⟫) (hsupp : W g = g)
    (U : H →ₗ[ℝ] (I → ℝ)) (habs : ∀ x i, U (J x) i = |U x i|)
    (hG : ∀ x, ⟪g,G x⟫ = ∑ j, m j * U g j *
      act m (fun i j => k * penalized K r l m k i j) (U x) j)
    (hb : ∀ x, |φ x| ≤ F) (hlip : CoordLip φ (fun j => U g j * m j)) (h : I → ℝ) :
    TestData Q W G J g (fun y => NoisyResponse.e K h r l m k (U y) φ) k L M F := by
  refine ⟨hk,major,hn,hw,hsym,hsupp,fun y => e_bounded K h r l m k (U y) hl hb,?_⟩
  intro y d t
  have he (s : ℝ) : U (y + s • d) = Affine.move (U y) (U d) s := by
    ext i
    simp [Affine.move]
  simp only [he]
  refine ⟨_,e_direction K h r l m k (U y) (U d) hl hlip.continuous.measurable hb t,?_⟩
  rw [hG, show U (J d) = (fun i => |U d i|) from funext (habs d)]
  exact (finite_pairing spin hl sym nn hk hm hb hlip h _ (U d)).trans (le_abs_self _)

end Finite

end QuarticField.Surface.LocalizePredictor
end
