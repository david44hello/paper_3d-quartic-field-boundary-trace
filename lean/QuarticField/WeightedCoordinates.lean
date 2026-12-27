-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalizePredictor

/-!
# Weighted coordinates for the finite surface space

`U` reads weighted pin values from Euclidean vectors. `of_schur` and
`major_of_schur` use bounds on the scaled kernel k Gₖ, as in the cutoff
estimates of Section 9. `fibre_of_patches` uses bounds on Gₖ itself, as in
the Hessian estimate. `testData_of_posterior` applies these coordinates to
the finite noisy observable.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace QuarticField.Surface.WeightedCoordinates

open CoupledDrift

abbrev H (l : ℕ) := EuclideanSpace ℝ (Fin l)

variable {l : ℕ}

/-- Divide Euclidean entries by the square roots of the masses. -/
def toCoords (m : Fin l → ℝ) : H l →ₗ[ℝ] (Fin l → ℝ) where
  toFun x i := x i / Real.sqrt (m i)
  map_add' x y := by
    funext i
    exact add_div _ _ _
  map_smul' a x := by
    funext i
    change (a * x i) / _ = a * (x i / _)
    rw [mul_div_assoc]

/-- Return to Euclidean entries. The masses occur here and in `toCoords`,
so the kernel operator itself has no positivity proof argument. -/
def fromCoords (m : Fin l → ℝ) : (Fin l → ℝ) →ₗ[ℝ] H l where
  toFun u := WithLp.toLp 2 fun i => u i * Real.sqrt (m i)
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact add_mul _ _ _
  map_smul' a u := by
    apply PiLp.ext
    intro i
    change a * u i * Real.sqrt (m i) = a * (u i * Real.sqrt (m i))
    exact mul_assoc _ _ _

/-- Isometric identification when the target carries the weighted pairing. -/
def U (m : Fin l → ℝ) (hm : ∀ i, 0 < m i) : H l ≃ₗ[ℝ] (Fin l → ℝ) where
  toLinearMap := toCoords m
  invFun := fromCoords m
  left_inv x := by
    apply PiLp.ext
    intro i
    exact div_mul_cancel₀ (x i) (Real.sqrt_pos.2 (hm i)).ne'
  right_inv u := by
    funext i
    exact mul_div_cancel_right₀ (u i) (Real.sqrt_pos.2 (hm i)).ne'

variable {m : Fin l → ℝ}

@[simp] theorem U_apply (hm : ∀ i, 0 < m i) (x : H l) (i : Fin l) :
    U m hm x i = x i / Real.sqrt (m i) := rfl

@[simp] theorem U_symm_apply (hm : ∀ i, 0 < m i) (u : Fin l → ℝ) (i : Fin l) :
    (U m hm).symm u i = u i * Real.sqrt (m i) := rfl

theorem inner_U (hm : ∀ i, 0 < m i) (x y : H l) :
    ∑ i, m i * U m hm x i * U m hm y i = ⟪x, y⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, U_apply, U_apply]
  have hs := (Real.sqrt_pos.2 (hm i)).ne'
  calc
    _ = (Real.sqrt (m i)) ^ 2 * (x i / Real.sqrt (m i)) * (y i / Real.sqrt (m i)) := by
      rw [Real.sq_sqrt (hm i).le]
    _ = x i * y i := by field_simp

theorem square_U (hm : ∀ i, 0 < m i) (x : H l) :
    square m (U m hm x) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_U hm x x]
  simp only [square, sq, mul_assoc]

/-- The kernel acts by integration against the masses in the original coordinates. -/
def actLinear (m : Fin l → ℝ) (K : Fin l → Fin l → ℝ) :
    (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ) where
  toFun := act m K
  map_add' u v := by
    funext i
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext i
    simp only [act, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Conjugate the weighted kernel by the coordinate identification. -/
def actOp (m : Fin l → ℝ) (K : Fin l → Fin l → ℝ) : H l →L[ℝ] H l :=
  LinearMap.toContinuousLinearMap ((fromCoords m).comp ((actLinear m K).comp (toCoords m)))

theorem actOp_apply (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x : H l) :
    actOp m K x = (U m hm).symm (act m K (U m hm x)) := rfl

theorem U_actOp (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x : H l) :
    U m hm (actOp m K x) = act m K (U m hm x) := by
  rw [actOp_apply hm, LinearEquiv.apply_symm_apply]

theorem inner_actOp (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x y : H l) :
    ⟪x, actOp m K y⟫ = ∑ i, m i * U m hm x i * act m K (U m hm y) i := by
  rw [← inner_U hm, U_actOp]

theorem inner_actOp_sum (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x y : H l) :
    ⟪x, actOp m K y⟫ =
      ∑ i, ∑ j, m i * m j * (K i j * U m hm x i * U m hm y j) := by
  rw [inner_actOp hm]
  simp only [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem inner_actOp_self (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x : H l) :
    ⟪x, actOp m K x⟫ = form m K (U m hm x) :=
  inner_actOp_sum hm K x x

theorem inner_drift (hm : ∀ i, 0 < m i) (K : Fin l → Fin l → ℝ) (x : H l) :
    ⟪x, (1 - actOp m K) x⟫ = square m (U m hm x) - form m K (U m hm x) := by
  change ⟪x, x - actOp m K x⟫ = _
  rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_actOp_self hm, square_U]

/-- Diagonal multiplication has the same entries before and after scaling. -/
def W (w : Fin l → ℝ) : H l →L[ℝ] H l :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i => w i * x i
    map_add' := by
      intro x y
      apply PiLp.ext
      intro i
      exact mul_add _ _ _
    map_smul' := by
      intro a x
      apply PiLp.ext
      intro i
      change w i * (a * x i) = a * (w i * x i)
      exact mul_left_comm _ _ _ }

@[simp] theorem W_apply (w : Fin l → ℝ) (x : H l) (i : Fin l) :
    W w x i = w i * x i := rfl

theorem U_W (hm : ∀ i, 0 < m i) (w : Fin l → ℝ) (x : H l) :
    U m hm (W w x) = w * U m hm x := by
  funext i
  rw [U_apply, W_apply, Pi.mul_apply, U_apply, mul_div_assoc]

theorem W_symmetric (w : Fin l → ℝ) (x y : H l) : ⟪x, W w y⟫ = ⟪W w x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, Real.inner_apply, W_apply, W_apply]
  ring

/-- Absolute value in the weighted coordinates is coordinatewise absolute
value in Euclidean space, a norm-preserving nonlinear operation. -/
def J (x : H l) : H l := WithLp.toLp 2 fun i => |x i|

@[simp] theorem J_apply (x : H l) (i : Fin l) : J x i = |x i| := rfl

theorem U_J (hm : ∀ i, 0 < m i) (x : H l) (i : Fin l) :
    U m hm (J x) i = |U m hm x i| := by
  rw [U_apply, U_apply, J_apply, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

@[simp] theorem norm_J (x : H l) : ‖J x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]

theorem W_J {w : Fin l → ℝ} (hw : ∀ i, 0 ≤ w i) (x : H l) :
    W w (J x) = J (W w x) := by
  apply PiLp.ext
  intro i
  rw [W_apply, J_apply, J_apply, W_apply, abs_mul, abs_of_nonneg (hw i)]

variable {w : Fin l → ℝ} {G : Fin l → Fin l → ℝ} {Q : H l →L[ℝ] H l} {k M : ℝ}

/-- The three cutoff estimates for time-dependent matrices dominated by
one symmetric kernel, with the constants from the weighted Schur test. -/
theorem of_schur (hm : ∀ i, 0 < m i) (hcomm : Commute Q (W w))
    (hk : 0 < k) (hM : 0 ≤ M) (hsym : ∀ i j, G i j = G j i)
    (hrow : ∀ i, row m G i ≤ 2)
    (hmoment : ∀ i, row m (second w G) i ≤ M * k ^ (-(2/3 : ℝ)))
    (K : ℝ → Fin l → Fin l → ℝ) (hK : ∀ t > 0, ∀ i j, |K t i j| ≤ G i j) :
    CutoffBounds Q (W w) (fun t => actOp m (K t))
      (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) :=
  CutoffBounds.of_schur hcomm hk hM (U m hm).toLinearMap (square_U hm) (U_W hm w)
    (fun i => (hm i).le) hsym hrow hmoment fun t ht => ⟨K t, hK t ht, U_actOp hm (K t)⟩

/-- The majorizing operator used to test the prediction gradient. -/
theorem major_of_schur (hm : ∀ i, 0 < m i) (hcomm : Commute Q (W w))
    (hk : 0 < k) (hM : 0 ≤ M) (hsym : ∀ i j, G i j = G j i)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, row m G i ≤ 2)
    (hmoment : ∀ i, row m (second w G) i ≤ M * k ^ (-(2/3 : ℝ))) :
    CutoffBounds Q (W w) (fun _ => actOp m G)
      (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) :=
  of_schur hm hcomm hk hM hsym hrow hmoment (fun _ => G)
    fun _ _ i j => (abs_of_nonneg (hG i j)).le

/-- A sensitivity envelope in the original pin coordinates becomes a
Euclidean test vector supported on precisely the same cutoff. -/
theorem W_support (hm : ∀ i, 0 < m i) {b : Fin l → ℝ}
    (hs : ∀ i, b i ≠ 0 → w i = 1) :
    W w ((U m hm).symm b) = (U m hm).symm b := by
  apply (U m hm).injective
  rw [U_W, LinearEquiv.apply_symm_apply]
  funext i
  by_cases hi : b i = 0
  · simp [hi]
  · simp [hs i hi]

/-- Specialize the finite posterior estimate to positive masses. The two
row estimates refer to the scaled penalized kernel. Its symmetry and
nonnegativity follow from the two-point function and posterior comparison. -/
theorem testData_of_posterior {K : Fin l → Fin l → ℝ} {r b : Fin l → ℝ} {a F : ℝ}
    {φ : (Fin l → ℝ) → ℝ} (spin : Inputs.SpinInequalities) (ha : 0 < a)
    (sym : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (hm : ∀ i, 0 < m i) (hcomm : Commute Q (W w))
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, b i ≠ 0 → w i = 1)
    (hk : 0 < k) (hM : 0 ≤ M)
    (hrow : ∀ i, row m (fun i j => k * penalized K r a m k i j) i ≤ 2)
    (hmoment : ∀ i, row m (second w (fun i j => k * penalized K r a m k i j)) i ≤
      M * k ^ (-(2/3 : ℝ)))
    (hb : ∀ x, |φ x| ≤ F) (hlip : PinGradient.CoordLip φ (fun j => b j * m j))
    (h : Fin l → ℝ) :
    LocalizePredictor.TestData Q (W w) (actOp m (fun i j => k * penalized K r a m k i j))
      J ((U m hm).symm b) (fun y => NoisyResponse.e K h r a m k (U m hm y) φ)
      k (Real.sqrt (2*M)) M F := by
  let G := fun i j => k * penalized K r a m k i j
  have hsym : ∀ i j, G i j = G j i := fun i j =>
    congrArg (k * ·) (pair_symm K (fun i => r i + k*m i) a i j)
  have hG (i j) : 0 ≤ G i j := by
    have hc := NoisyResponse.posterior_cov K h r a m k 0 spin ha sym nn i j
    exact mul_nonneg hk.le (hc.1.trans hc.2)
  have major := major_of_schur hm hcomm hk hM hsym hG hrow hmoment
  refine LocalizePredictor.TestData.of_posterior spin ha sym nn hk (fun i => (hm i).le)
    major norm_J (W_J hw) (W_symmetric w) (W_support hm hs) (U m hm).toLinearMap
    (U_J hm) (inner_actOp hm G _) hb ?_ h
  simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hlip

/-- Transfer patch coercivity to the Euclidean drift `1 - k C(t)`. The
supplied projection has range in the subspace of zero weighted sums
on each patch. The kernel G in this lemma is unscaled. -/
theorem fibre_of_patches {P : Type*} (patch : Fin l → P)
    {A b d c : ℝ} (hm : ∀ i, 0 < m i) (hk : 0 < k)
    (hc : 0 < c) (hgap : k*c ≤ b*d*k/2 - A * Real.sqrt k)
    (proj : ∀ x, Q (Q x) = Q x) (sym : ∀ x y, ⟪x, Q y⟫ = ⟪Q x, y⟫)
    (zero : ∀ x, Q x = x → ∀ i, ∑ j, m j * samePatch patch i j * U m hm x j = 0)
    (hsym : ∀ i j, G i j = G j i)
    (hr : ∀ i, row m G i ≤ 1/k + A * Real.sqrt k / k^2)
    (hd : 0 ≤ d) (hmass : ∀ i, b / k^2 ≤ row m (samePatch patch) i)
    (hnear : ∀ i j, patch i = patch j → d*k ≤ G i j)
    (C : ℝ → Fin l → Fin l → ℝ) (hC : ∀ t > 0, ∀ i j, 0 ≤ C t i j ∧ C t i j ≤ G i j) :
    Fibre Q (fun t => actOp m (fun i j => k * C t i j)) c := by
  refine ⟨hc, proj, sym, ?_⟩
  intro t ht x hx
  have gap := patch_coercivity hk (fun i => (hm i).le) hsym
    (fun i j => (hC t ht i j).1) (fun i j => (hC t ht i j).2) hr
    patch hd hmass hnear (zero x hx)
  have scale : form m (fun i j => k * C t i j) (U m hm x) = k * form m (C t) (U m hm x) := by
    simp only [form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [inner_drift hm, scale, ← square_U hm x]
  apply le_of_mul_le_mul_left _ hk
  have low := mul_le_mul_of_nonneg_right hgap (square_nonneg (fun i => (hm i).le) (U m hm x))
  linarith only [low, gap]

end QuarticField.Surface.WeightedCoordinates
end
