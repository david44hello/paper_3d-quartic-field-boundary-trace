-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.DirectionBound

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace QuarticField.Surface.SynchronousFibre
open DirectionBound CoupledDrift LocalizePredictor PinGradient

variable {I : Type} [Fintype I] {Λ H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : I → I → ℝ} {h r m w : I → ℝ} {L k A a d M : ℝ}
  {U : H →ₗ[ℝ] (I → ℝ)} {Q W : H →L[ℝ] H} {B : H → H → H →L[ℝ] H}
  {G : H → H} {b : Λ → Fixed m → ℝ}

/-- The operator for x,y represents k times the posterior covariance
averaged along the segment from U y in the direction U (x-y). -/
def Realizes (J : I → I → ℝ) (h r m : I → ℝ) (L k : ℝ)
    (U : H →ₗ[ℝ] (I → ℝ)) (B : H → H → H →L[ℝ] H) : Prop :=
  ∀ x y, Represents m U (fun _ => B x y)
    (fun _ => lineKernel J h r L m k (U y) (U (x-y)))

/-- Endpoint identity for the drift scaled by the inverse noise precision. -/
def Increments (G : H → H) (B : H → H → H →L[ℝ] H) : Prop :=
  ∀ x y, G x - G y = -((1 - B x y) (x-y))

/-- Only the observed sites enter the sharp row hypothesis. -/
structure Rows (J : I → I → ℝ) (r m : I → ℝ) (L k A : ℝ) : Prop where
  spin : Inputs.SpinInequalities
  quartic : 0 < L
  symm : ∀ i j, J i j = J j i
  ferro : ∀ i j, 0 ≤ J i j
  positive : 0 < k
  mass : ∀ i, 0 ≤ m i
  sharp : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2
  large : A ≤ Real.sqrt k

/-- An orthogonal projection whose range maps under U into the
directions with zero weighted patch averages. -/
structure PatchFibre (J : I → I → ℝ) (r m : I → ℝ) (L k A a d : ℝ)
    (U : H →ₗ[ℝ] (I → ℝ)) (Q : H →L[ℝ] H) (b : Λ → Fixed m → ℝ) : Prop where
  project : ∀ x, Q (Q x) = Q x
  symmetric : ∀ x z, ⟪x,Q z⟫ = ⟪Q x,z⟫
  range : ∀ x, Q x = x → SoftHessian.Fibre m b (U x)
  cover : SoftHessian.Cover m (penalized J r L m k) k a d b
  area : 0 < a
  lower : 0 < d
  large : (8*A / (d*a))^2 ≤ k

theorem Realizes.along (rep : Realizes J h r m L k U B) (X Y : ℝ → H) :
    Represents m U (fun t => B (X t) (Y t))
      (fun t => lineKernel J h r L m k (U (Y t)) (U (X t - Y t))) :=
  ⟨(rep 0 0).inner,fun t ht => (rep (X t) (Y t)).action t ht⟩

/-- Coordinates of nonzero mass separate vectors by the weighted norm identity. -/
theorem Realizes.ext (rep : Realizes J h r m L k U B) {x y : H}
    (he : ∀ i, m i ≠ 0 → U x i = U y i) : x = y := by
  have hz : ‖x-y‖ ^ 2 = 0 := by
    rw [← (rep x y).square_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : m i = 0
    · simp [hi]
    simp [map_sub, he i hi]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

/-- The increment assumption itself follows when G reads the normalized
score on the actual pins. The other coordinates of U need no prescription. -/
theorem Realizes.increments (rep : Realizes J h r m L k U B) (hl : 0 < L)
    (score : ∀ x i, m i ≠ 0 → U (G x) i = drift J h r L m k (U x) i) :
    Increments G B := by
  intro x y
  apply rep.ext
  intro i hi
  have e := congrFun (drift_increment J h r m k (U y) (U (x-y)) hl) i
  rw [show U y + U (x-y) = U x by rw [map_sub]; abel] at e
  change U (G x - G y) i = U (-((x-y) - B x y (x-y))) i
  rw [map_sub U (G x), Pi.sub_apply, score x i hi, score y i hi, map_neg,
    Pi.neg_apply, map_sub U (x-y), Pi.sub_apply, (rep x y).action 1 one_pos _ i hi]
  exact e

theorem Realizes.fibre (rep : Realizes J h r m L k U B) (rows : Rows J r m L k A)
    (patch : PatchFibre J r m L k A a d U Q b) (X Y : ℝ → H) :
    Fibre Q (fun t => B (X t) (Y t)) (d*a/8) :=
  coupled_fibre (rep.along X Y) patch.project patch.symmetric patch.range patch.cover
    rows.spin rows.quartic rows.symm rows.ferro rows.positive rows.mass patch.area patch.lower
    rows.sharp patch.large

theorem Realizes.cutoff (rep : Realizes J h r m L k U B) (rows : Rows J r m L k A)
    (hcomm : Commute Q W) (hw : ∀ x i, m i ≠ 0 → U (W x) i = w i * U x i)
    (hM : 0 ≤ M)
    (moment : ∀ i, m i ≠ 0 → row m (second w (fun u v => k * penalized J r L m k u v)) i
      ≤ M * k ^ (-(2/3 : ℝ))) (X Y : ℝ → H) :
    CutoffBounds Q W (fun t => B (X t) (Y t))
      (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) :=
  coupled_cutoff (rep.along X Y) hcomm hw rows.spin rows.quartic rows.symm rows.ferro
    rows.positive rows.mass hM rows.sharp rows.large moment

/-- The zeroth Schur bound needs no cutoff moment. Apply the existing
kernel estimate with the identically zero cutoff. -/
theorem Realizes.kernel_bound (rep : Realizes J h r m L k U B)
    (rows : Rows J r m L k A) (x y : H) : ‖B x y‖ ≤ 2 := by
  have ops := rep.cutoff (Q := 0) (W := 0) (w := 0) (M := 0) rows
    (Commute.refl _) (by simp) le_rfl (by simp [row, second]) (fun _ => x) (fun _ => y)
  exact ops.kernel 1 one_pos

/-- Uniform global Lipschitz constant of the unprojected drift. -/
theorem Realizes.lipschitz (rep : Realizes J h r m L k U B)
    (rows : Rows J r m L k A) (inc : Increments G B) : LipschitzWith 3 G := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, inc x y, norm_neg]
  change ‖(x-y) - B x y (x-y)‖ ≤ _ * ‖x-y‖
  refine (norm_sub_le _ _).trans ?_
  rw [show ((3 : NNReal) : ℝ) = 3 by norm_num]
  linarith only [(B x y).le_of_opNorm_le (rep.kernel_bound rows x y) (x-y)]

/-- Dissipativity when the two arguments have the same patch averages. -/
theorem Realizes.dissipative (rep : Realizes J h r m L k U B)
    (rows : Rows J r m L k A) (inc : Increments G B)
    (patch : PatchFibre J r m L k A a d U Q b)
    (x y : H) (hxy : Q (x-y) = x-y) :
    ⟪x-y,G x - G y⟫ ≤ -(d*a/8 * ‖x-y‖ ^ 2) := by
  have fib := rep.fibre rows patch (fun _ => x) (fun _ => y)
  rw [inc x y, inner_neg_right]
  exact neg_le_neg (fib.coercive 1 one_pos _ hxy)

theorem PatchFibre.contract (patch : PatchFibre J r m L k A a d U Q b) (x : H) :
    ‖Q x‖ ≤ ‖x‖ := by
  have he := patch.symmetric x (Q x)
  rw [patch.project, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have ht := norm_sub_sq_real x (Q x)
  linarith only [ht, he, sq_nonneg (‖x - Q x‖)]

/-- The vector field for a Langevin trajectory on the fibre with base z. -/
def projected (Q : H →L[ℝ] H) (G : H → H) (z u : H) : H := Q (G (z+u))

/-- The projected drift maps into the fibre and is globally 3-Lipschitz.
Its restriction to the fibre is strictly dissipative with the same gain
for every base z. -/
theorem langevin_bounds (rep : Realizes J h r m L k U B)
    (rows : Rows J r m L k A) (inc : Increments G B)
    (patch : PatchFibre J r m L k A a d U Q b) (z : H) :
    0 < d*a/8 ∧ (∀ u, Q (projected Q G z u) = projected Q G z u) ∧
    LipschitzWith 3 (projected Q G z) ∧
    ∀ u v, Q u = u → Q v = v →
      ⟪u-v,projected Q G z u - projected Q G z v⟫ ≤ -(d*a/8 * ‖u-v‖ ^ 2) := by
  refine ⟨div_pos (mul_pos patch.lower patch.area) (by norm_num), fun u => patch.project _,
    LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro u v
    have ht := (rep.lipschitz rows inc).dist_le_mul (z+u) (z+v)
    rw [dist_add_left] at ht
    refine le_trans ?_ ht
    rw [projected, projected, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact patch.contract _
  · intro u v hu hv
    have he : Q (u-v) = u-v := by rw [map_sub, hu, hv]
    have hd := rep.dissipative rows inc patch (z+u) (z+v)
      (by rwa [add_sub_add_left_eq_sub])
    rw [add_sub_add_left_eq_sub] at hd
    rw [projected, projected, ← map_sub, patch.symmetric, he]
    exact hd

/-- Cancellation of the common noise leaves the deterministic projected
difference. Continuity from the right at zero suffices since the positive
time derivatives supply continuity everywhere else. -/
theorem difference (inc : Increments G B) {z z' : H} {u u' : ℝ → H}
    (hu : u 0 = 0) (hu' : u' 0 = 0)
    (hc : ContinuousWithinAt (fun t => u t - u' t) (Ici 0) 0)
    (hd : ∀ t > 0, HasDerivAt (fun s => u s - u' s)
      (Q (G (z + u t) - G (z' + u' t))) t) :
    Difference Q (fun t => B (z + u t) (z' + u' t)) (z-z') (fun t => u t - u' t) := by
  refine ⟨by simp [hu,hu'], ?_, ?_⟩
  · intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h|h
    · subst t
      exact hc
    · exact (hd t h).continuousAt.continuousWithinAt
  · intro t ht
    have he := hd t ht
    rw [inc (z + u t) (z' + u' t), map_neg,
      show z + u t - (z' + u' t) = u t - u' t + (z-z') by abel] at he
    exact he

section Stochastic
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  {μ : Measure Ω} {law : Z → Measure H} {ι : Z → H}

/-- S39. Choose the line-averaged operator along the actual pair of
paths. Each segment starts at the second full noisy state and ends at
the first. All three constants are independent of the path and time. -/
theorem synchronous (rep : Realizes J h r m L k U B) (rows : Rows J r m L k A)
    (inc : Increments G B) (patch : PatchFibre J r m L k A a d U Q b)
    (hcomm : Commute Q W) (hw : ∀ x i, m i ≠ 0 → U (W x) i = w i * U x i)
    (hM : 0 ≤ M)
    (moment : ∀ i, m i ≠ 0 → row m (second w (fun u v => k * penalized J r L m k u v)) i
      ≤ M * k ^ (-(2/3 : ℝ)))
    (paths : Trajectories μ law ι Q G) :
    Synchronous μ law ι Q W (d*a/8) k (Real.sqrt (2*M)) M := by
  intro z z'
  obtain ⟨u,u',hu,hu',hd⟩ := paths z z'
  refine ⟨u,u',hu,hu',?_⟩
  filter_upwards [hu.start,hu'.start,hd] with ω h0 h0' he
  let X := fun t => ι z + u t ω
  let Y := fun t => ι z' + u' t ω
  exact ⟨fun t => B (X t) (Y t),rep.fibre rows patch X Y,
    rep.cutoff rows hcomm hw hM moment X Y,
    difference (u := fun t => u t ω) (u' := fun t => u' t ω) inc h0 h0' he.1 he.2⟩

end Stochastic

end QuarticField.Surface.SynchronousFibre
end
