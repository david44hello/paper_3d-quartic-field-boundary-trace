-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Localization

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace QuarticField.Surface.CoupledDrift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A last-exit comparison on real time. Above the proposed radius
the derivative of the squared norm is nonpositive. No differentiability
at time zero or at times when the vector vanishes is needed. -/
theorem norm_barrier {v : ℝ → H} {R : ℝ} (hR : 0 ≤ R) (h0 : v 0 = 0)
    (hc : ContinuousOn v (Ici 0))
    (hd : ∀ t > 0, R < ‖v t‖ → ∃ u, HasDerivAt v u t ∧ ⟪v t, u⟫ ≤ 0)
    (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ R := by
  by_contra! h
  let S := {s : ℝ | s ∈ Icc 0 t ∧ ‖v s‖ ≤ R}
  have hclosed : IsClosed S :=
    isClosed_Icc.isClosed_le (hc.norm.mono Icc_subset_Ici_self) continuousOn_const
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)
  obtain ⟨s,hs,hmax⟩ := hcomp.exists_isGreatest
    (show S.Nonempty from ⟨0,⟨le_rfl,ht⟩,by rw [h0,norm_zero]; exact hR⟩)
  let f (a : ℝ) := ‖v a‖ ^ 2
  have hder (a : ℝ) (ha : a ∈ interior (Icc s t)) :
      DifferentiableAt ℝ f a ∧ deriv f a ≤ 0 := by
    rw [interior_Icc] at ha
    have hpos := hs.1.1.trans_lt ha.1
    have habove : R < ‖v a‖ := lt_of_not_ge fun hle =>
      ha.1.not_ge (hmax (show a ∈ S from ⟨⟨hpos.le,ha.2.le⟩,hle⟩))
    obtain ⟨u,hu,hinner⟩ := hd a hpos habove
    exact ⟨hu.norm_sq.differentiableAt, hu.norm_sq.deriv.trans_le
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hinner)⟩
  have hf : ContinuousOn f (Icc s t) :=
    (hc.norm.pow 2).mono fun _ ha => hs.1.1.trans ha.1
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf
    (fun a ha => (hder a ha).1.differentiableWithinAt) (fun a ha => (hder a ha).2)
  have he : ‖v t‖ ^ 2 ≤ ‖v s‖ ^ 2 := hm (left_mem_Icc.mpr hs.1.2)
    (right_mem_Icc.mpr hs.1.2) hs.1.2
  exact h.not_ge (((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans hs.2)

variable {Q W T : H →L[ℝ] H} {B : ℝ → H →L[ℝ] H}
  {δ : H} {v f : ℝ → H} {c F : ℝ}

/-- An orthogonal projection and a uniform coercivity constant on its
range. For an idempotent Q, membership in the range is exactly Q x = x.
Only the quadratic form of the drift A(t) = Id - B(t) is required. -/
structure Fibre (Q : H →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (c : ℝ) : Prop where
  positive : 0 < c
  project : ∀ x, Q (Q x) = Q x
  symmetric : ∀ x y, ⟪x, Q y⟫ = ⟪Q x, y⟫
  coercive : ∀ t > 0, ∀ x, Q x = x → c * ‖x‖ ^ 2 ≤ ⟪x, (1 - B t) x⟫

/-- The synchronous noise has cancelled. This hypothesis concerns only
the difference path, with delta representing the fixed data difference. -/
structure Difference (Q : H →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (δ : H) (v : ℝ → H) : Prop where
  zero : v 0 = 0
  cont : ContinuousOn v (Ici 0)
  equation : ∀ t > 0, HasDerivAt v (-Q ((1 - B t) (v t + δ))) t

/-- Projected velocities and zero initial data imply confinement to the
fibre. This also treats the possibly infinite-dimensional null space. -/
theorem in_range (hQ : ∀ x, Q (Q x) = Q x) (h0 : v 0 = 0)
    (hc : ContinuousOn v (Ici 0)) (hder : ∀ t > 0, ∃ y, HasDerivAt v (-Q y) t)
    (t : ℝ) (ht : 0 ≤ t) : Q (v t) = v t := by
  have h : ‖Q (v t) - v t‖ ≤ 0 := by
    refine norm_barrier (v := fun s => Q (v s) - v s) le_rfl (by simp [h0])
      ((Q.continuous.comp_continuousOn hc).sub hc) ?_ t ht
    intro s hs _
    obtain ⟨y,hy⟩ := hder s hs
    have he := (Q.hasFDerivAt.comp_hasDerivAt s hy).fun_sub hy
    rw [map_neg, hQ, sub_self] at he
    exact ⟨0, he, by simp⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem Difference.fixed (path : Difference Q B δ v) (fib : Fibre Q B c)
    (t : ℝ) (ht : 0 ≤ t) : Q (v t) = v t :=
  in_range fib.project path.zero path.cont (fun s hs => ⟨_,path.equation s hs⟩) t ht

/-- A forced projected drift starting at zero remains in the ball of
radius F/c. The forcing may depend on the path. -/
theorem forced_bound (fib : Fibre Q B c) (h0 : v 0 = 0)
    (hc : ContinuousOn v (Ici 0))
    (hder : ∀ t > 0, HasDerivAt v (-Q ((1 - B t) (v t) + f t)) t)
    (hF : 0 ≤ F) (hf : ∀ t > 0, ‖f t‖ ≤ F)
    (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ F / c := by
  refine norm_barrier (div_nonneg hF fib.positive.le) h0 hc ?_ t ht
  intro a ha hlarge
  have hfix := in_range fib.project h0 hc (fun s hs => ⟨_,hder s hs⟩) a ha.le
  have hco := fib.coercive a ha (v a) hfix
  have hforce := real_inner_le_norm (v a) (-(f a))
  rw [inner_neg_right, norm_neg] at hforce
  have hsize := (hf _ ha).trans ((div_lt_iff₀ fib.positive).mp hlarge).le
  refine ⟨_,hder a ha,?_⟩
  rw [inner_neg_right, fib.symmetric, hfix, inner_add_right]
  linarith only [hco,hforce,mul_le_mul_of_nonneg_left hsize (norm_nonneg (v a))]

/-- The ordered commutator [T,A]. -/
def bracket (T A : H →L[ℝ] H) : H →L[ℝ] H := T * A - A * T

theorem bracket_apply (T A : H →L[ℝ] H) (x : H) :
    bracket T A x = T (A x) - A (T x) := rfl

theorem bracket_drift (T A : H →L[ℝ] H) :
    bracket T (1 - A) = -bracket T A := by
  unfold bracket
  noncomm_ring

/-- The squared cutoff has a first commutator acting on the once-weighted
input and a double commutator acting on the original input. -/
theorem bracket_square (W A : H →L[ℝ] H) (x : H) :
    bracket (W^2) A x = (bracket W A (W x) + bracket W A (W x)) +
      bracket W (bracket W A) x := by
  unfold bracket
  rw [commutator_sq, two_mul, add_mul]
  rfl

private theorem commute_apply (h : Commute Q T) (x : H) : Q (T x) = T (Q x) :=
  congrArg (fun U : H →L[ℝ] H => U x) h.eq

private theorem square_kills (h : W δ = 0) : (W^2) δ = 0 := by
  rw [pow_two]
  change W (W δ) = 0
  rw [h, map_zero]

/-- A commuting cutoff killing the data difference moves through the
equation at the cost of its commutator with the drift. -/
theorem Difference.cutoff_deriv (path : Difference Q B δ v)
    (hQT : Commute Q T) (hT : T δ = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => T (v s))
      (-Q ((1 - B t) (T (v t)) + bracket T (1 - B t) (v t + δ))) t := by
  have h := T.hasFDerivAt.comp_hasDerivAt t (path.equation t ht)
  rw [map_neg, commute_apply hQT.symm] at h
  have he : (1 - B t) (T (v t)) + bracket T (1 - B t) (v t + δ) =
      T ((1 - B t) (v t + δ)) := by
    rw [bracket_apply, map_add T, hT, add_zero]
    abel
  rw [he]
  exact h

/-- The exact projected identity in the paper, valid for both T = W
and T = W², with no derivative of B needed. -/
theorem Difference.projected_deriv (path : Difference Q B δ v) (fib : Fibre Q B c)
    (hQT : Commute Q T) (hT : T δ = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => T (v s))
      (-Q ((1 - B t) (Q (T (v t)))) - Q (bracket T (1 - B t) (v t + δ))) t := by
  rw [commute_apply hQT, path.fixed fib t ht.le, sub_eq_add_neg, ← neg_add, ← map_add]
  exact path.cutoff_deriv hQT hT ht

/-- Ordinary sensitivity, including shifts of the retained data. -/
theorem Difference.bound (path : Difference Q B δ v) (fib : Fibre Q B c)
    (hB : ∀ t > 0, ‖B t‖ ≤ 2) (t : ℝ) (ht : 0 ≤ t) :
    ‖v t‖ ≤ 3/c * ‖δ‖ := by
  rw [div_mul_eq_mul_div]
  refine forced_bound (f := fun a => (1 - B a) δ) fib path.zero path.cont ?_
    (by positivity) ?_ t ht
  · intro a ha
    rw [← map_add]
    exact path.equation a ha
  · intro a ha
    change ‖δ - B a δ‖ ≤ 3 * ‖δ‖
    exact (norm_sub_le _ _).trans (by linarith only [(B a).le_of_opNorm_le (hB a ha) δ])

/-- A bound on the unprojected commutator forcing controls the weighted
difference. Orthogonality removes Q from the energy pairing. -/
theorem Difference.cutoff_bound (path : Difference Q B δ v) (fib : Fibre Q B c)
    (hQT : Commute Q T) (hT : T δ = 0) (hF : 0 ≤ F)
    (hf : ∀ t > 0, ‖bracket T (B t) (v t + δ)‖ ≤ F)
    (t : ℝ) (ht : 0 ≤ t) : ‖T (v t)‖ ≤ F/c := by
  refine forced_bound (v := fun s => T (v s))
    (f := fun s => bracket T (1 - B s) (v s + δ)) fib (by simp [path.zero])
    (T.continuous.comp_continuousOn path.cont) (fun _ hs => path.cutoff_deriv hQT hT hs)
    hF ?_ t ht
  intro s hs
  rw [bracket_drift]
  change ‖-(bracket T (B s) (v s + δ))‖ ≤ F
  rw [norm_neg]
  exact hf s hs

variable {L M k : ℝ}

/-- Uniform operator hypotheses on the positive half-line. The two
commutator constants can carry their respective powers of k. -/
structure CutoffBounds (Q W : H →L[ℝ] H) (B : ℝ → H →L[ℝ] H) (L M : ℝ) : Prop where
  commutes : Commute Q W
  kernel : ∀ t > 0, ‖B t‖ ≤ 2
  first : ∀ t > 0, ‖bracket W (B t)‖ ≤ L
  second : ∀ t > 0, ‖bracket W (bracket W (B t))‖ ≤ M

/-- The unweighted multiplier for d = v + δ. -/
def totalFactor (c : ℝ) := 1 + 3/c

/-- The first commutator is applied to d. -/
def firstFactor (c L : ℝ) := L * totalFactor c / c

/-- The first commutator is now applied to Wd and the second to d. -/
def secondFactor (c L M : ℝ) := (2*L * firstFactor c L + M * totalFactor c) / c

theorem Difference.total_bound (path : Difference Q B δ v) (fib : Fibre Q B c)
    (hB : ∀ t > 0, ‖B t‖ ≤ 2) (t : ℝ) (ht : 0 ≤ t) :
    ‖v t + δ‖ ≤ totalFactor c * ‖δ‖ := by
  refine (norm_add_le _ _).trans ?_
  unfold totalFactor
  linarith only [path.bound fib hB t ht]

theorem Difference.first_bound (path : Difference Q B δ v) (fib : Fibre Q B c)
    (ops : CutoffBounds Q W B L M) (far : W δ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖W (v t)‖ ≤ firstFactor c L * ‖δ‖ := by
  have hc := fib.positive
  have hL := (norm_nonneg _).trans (ops.first 1 one_pos)
  rw [firstFactor, div_mul_eq_mul_div]
  refine path.cutoff_bound fib ops.commutes far (by unfold totalFactor; positivity) ?_ t ht
  intro s hs
  refine ((bracket W (B s)).le_of_opNorm_le (ops.first s hs) _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (path.total_bound fib ops.kernel s hs.le) hL

theorem bracket_square_bound {A : H →L[ℝ] H} (h₁ : ‖bracket W A‖ ≤ L)
    (h₂ : ‖bracket W (bracket W A)‖ ≤ M) (x : H) :
    ‖bracket (W^2) A x‖ ≤ 2*L * ‖W x‖ + M * ‖x‖ := by
  rw [bracket_square]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((bracket W (bracket W A)).le_of_opNorm_le h₂ x))
  refine (norm_add_le _ _).trans ?_
  linarith only [(bracket W A).le_of_opNorm_le h₁ (W x)]

theorem Difference.second_bound (path : Difference Q B δ v) (fib : Fibre Q B c)
    (ops : CutoffBounds Q W B L M) (far : W δ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖(W^2) (v t)‖ ≤ secondFactor c L M * ‖δ‖ := by
  have hc := fib.positive
  have hL := (norm_nonneg _).trans (ops.first 1 one_pos)
  have hM := (norm_nonneg _).trans (ops.second 1 one_pos)
  rw [secondFactor, div_mul_eq_mul_div]
  refine path.cutoff_bound fib (ops.commutes.pow_right 2) (square_kills far)
    (by unfold firstFactor totalFactor; positivity) ?_ t ht
  intro s hs
  refine (bracket_square_bound (ops.first s hs) (ops.second s hs) _).trans ?_
  rw [map_add W, far, add_zero, add_mul, mul_assoc (2*L), mul_assoc M]
  exact add_le_add (mul_le_mul_of_nonneg_left (path.first_bound fib ops far s hs.le)
    (mul_nonneg zero_le_two hL))
    (mul_le_mul_of_nonneg_left (path.total_bound fib ops.kernel s hs.le) hM)

theorem first_scale (c L k : ℝ) :
    firstFactor c (L * k ^ (-(1/3 : ℝ))) = firstFactor c L * k ^ (-(1/3 : ℝ)) := by
  unfold firstFactor
  ring

private theorem thirds (hk : 0 < k) :
    k ^ (-(2/3 : ℝ)) = k ^ (-(1/3 : ℝ)) * k ^ (-(1/3 : ℝ)) := by
  rw [← Real.rpow_add hk]
  norm_num

theorem second_scale (c L M : ℝ) (hk : 0 < k) :
    secondFactor c (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) =
      secondFactor c L M * k ^ (-(2/3 : ℝ)) := by
  rw [secondFactor, first_scale, secondFactor, thirds hk]
  ring

/-- The deterministic part of the synchronous coupling in Lemma 9.2.
The initial path is arbitrary subject to Difference. The coefficients
are explicit functions of c, L and M, independent of time and k. -/
theorem scaled_bounds (fib : Fibre Q B c) (path : Difference Q B δ v)
    (hk : 0 < k) (ops : CutoffBounds Q W B (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))))
    (far : W δ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖v t‖ ≤ 3/c * ‖δ‖ ∧
    ‖W (v t)‖ ≤ firstFactor c L * k ^ (-(1/3 : ℝ)) * ‖δ‖ ∧
    ‖(W^2) (v t)‖ ≤ secondFactor c L M * k ^ (-(2/3 : ℝ)) * ‖δ‖ ∧
    ‖v t + δ‖ ≤ totalFactor c * ‖δ‖ ∧
    ‖W (v t + δ)‖ ≤ firstFactor c L * k ^ (-(1/3 : ℝ)) * ‖δ‖ ∧
    ‖(W^2) (v t + δ)‖ ≤ secondFactor c L M * k ^ (-(2/3 : ℝ)) * ‖δ‖ := by
  have h₁ := path.first_bound fib ops far t ht
  have h₂ := path.second_bound fib ops far t ht
  rw [first_scale] at h₁
  rw [second_scale c L M hk] at h₂
  rw [map_add W, far, add_zero, map_add (W^2), square_kills far, add_zero]
  exact ⟨path.bound fib ops.kernel t ht,h₁,h₂,path.total_bound fib ops.kernel t ht,h₁,h₂⟩

/-- When P averages patches, the fibre is its kernel and Q = Id - P.
The gap need only be verified on vectors with vanishing averages. -/
theorem Fibre.of_complement {P : H →L[ℝ] H} (hc : 0 < c)
    (proj : ∀ x, P (P x) = P x) (sym : ∀ x y, ⟪x, P y⟫ = ⟪P x, y⟫)
    (gap : ∀ t > 0, ∀ x, P x = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, (1 - B t) x⟫) :
    Fibre (1 - P) B c := by
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x
    change x - P x - P (x - P x) = x - P x
    rw [map_sub, proj, sub_self, sub_zero]
  · intro x y
    change ⟪x, y - P y⟫ = ⟪x - P x, y⟫
    rw [inner_sub_right, inner_sub_left, sym]
  · intro t ht x hx
    change x - P x = x at hx
    exact gap t ht x (sub_eq_self.mp hx)

theorem commute_complement {P : H →L[ℝ] H} (h : Commute P W) :
    Commute (1 - P) W := by
  show (1 - P) * W = W * (1 - P)
  rw [sub_mul, mul_sub, one_mul, mul_one, h.eq]

private theorem opNorm_of_square (T : H →L[ℝ] H) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, ‖T x‖ ^ 2 ≤ D ^ 2 * ‖x‖ ^ 2) : ‖T‖ ≤ D :=
  T.opNorm_le_bound hD fun x =>
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg x))).mp
      (by rw [mul_pow]; exact h x)

section Coordinates
variable {I : Type*} [Fintype I] {m w : I → ℝ} {G : I → I → ℝ}

/-- A coordinate realization of the commutator on the weighted space. -/
theorem bracket_coordinates (U : H →ₗ[ℝ] (I → ℝ))
    (hw : ∀ x, U (W x) = w * U x)
    (hT : ∀ x, U (T x) = act m G (U x)) (x : H) :
    U (bracket W T x) = act m (comm w G) (U x) := by
  rw [bracket_apply, map_sub, hw, hT, hT, hw, comm_apply]

/-- Apply the Schur estimates from Localization to the time-dependent
kernel dominated by G. U gives the weighted coordinates. In the paper
G is k times the penalized two-point function on the pins. -/
theorem CutoffBounds.of_schur (hcomm : Commute Q W) (hk : 0 < k) (hM : 0 ≤ M)
    (U : H →ₗ[ℝ] (I → ℝ)) (hn : ∀ x, square m (U x) = ‖x‖ ^ 2)
    (hw : ∀ x, U (W x) = w * U x)
    (hm : ∀ i, 0 ≤ m i) (hsym : ∀ i j, G i j = G j i)
    (hrow : ∀ i, row m G i ≤ 2)
    (hmoment : ∀ i, row m (QuarticField.Surface.second w G) i ≤ M * k ^ (-(2/3 : ℝ)))
    (hB : ∀ t > 0, ∃ K : I → I → ℝ, (∀ i j, |K i j| ≤ G i j) ∧
      ∀ x, U (B t x) = act m K (U x)) :
    CutoffBounds Q W B (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))) := by
  let D := M * k ^ (-(2/3 : ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  have hfirst : (Real.sqrt (2*M) * k ^ (-(1/3 : ℝ))) ^ 2 = 2*D := by
    unfold D
    rw [mul_pow, Real.sq_sqrt (by positivity), thirds hk]
    ring
  have bounds (t : ℝ) (ht : 0 < t) (x : H) :
      ‖B t x‖ ^ 2 ≤ 2 ^ 2 * ‖x‖ ^ 2 ∧
      ‖bracket W (B t) x‖ ^ 2 ≤ 2*D * ‖x‖ ^ 2 ∧
      ‖bracket W (bracket W (B t)) x‖ ^ 2 ≤ D ^ 2 * ‖x‖ ^ 2 := by
    obtain ⟨K,hK,hact⟩ := hB t ht
    have h₁ := bracket_coordinates U hw hact
    have h₂ := bracket_coordinates U hw h₁
    have ha := cutoff_bounds hm zero_le_two hD hsym hK hrow hmoment (U x)
    rw [← hact, ← h₁, ← h₂, hn, hn, hn, hn] at ha
    exact ha
  refine ⟨hcomm, fun t ht => opNorm_of_square _ zero_le_two (fun x => (bounds t ht x).1),
    ?_, fun t ht => opNorm_of_square _ hD (fun x => (bounds t ht x).2.2)⟩
  intro t ht
  apply opNorm_of_square _ (by positivity)
  intro x
  rw [hfirst]
  exact (bounds t ht x).2.1

end Coordinates

/-- Move the squared cutoff past a second operator, for example the
majorizing operator k Gₖ in the predictor estimate. -/
theorem weighted_image {G : H →L[ℝ] H} (hG : ‖G‖ ≤ 2)
    (h₁ : ‖bracket W G‖ ≤ L) (h₂ : ‖bracket W (bracket W G)‖ ≤ M) (x : H) :
    ‖(W^2) (G x)‖ ≤ 2 * ‖(W^2) x‖ + (2*L * ‖W x‖ + M * ‖x‖) := by
  have he : (W^2) (G x) = G ((W^2) x) + bracket (W^2) G x := by
    rw [bracket_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (G.le_of_opNorm_le hG _)
    (bracket_square_bound h₁ h₂ x))

def imageFactor (c L M : ℝ) :=
  2 * secondFactor c L M + (2*L * firstFactor c L + M * totalFactor c)

/-- Final deterministic pairing for the distant-data estimate. The map
J models coordinatewise absolute value, which preserves the weighted norm
and commutes with the nonnegative cutoff. G may differ from every B(t). -/
theorem tested_bound (fib : Fibre Q B c) (path : Difference Q B δ v)
    (hk : 0 < k) (ops : CutoffBounds Q W B (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))))
    (far : W δ = 0) {G : H →L[ℝ] H}
    (major : CutoffBounds Q W (fun _ => G) (L * k ^ (-(1/3 : ℝ))) (M * k ^ (-(2/3 : ℝ))))
    (J : H → H) (hn : ∀ x, ‖J x‖ = ‖x‖) (hw : ∀ x, W (J x) = J (W x))
    (g : H) (t : ℝ) (ht : 0 ≤ t) :
    |⟪g, (W^2) (G (J (v t + δ)))⟫| ≤
      ‖g‖ * (imageFactor c L M * k ^ (-(2/3 : ℝ)) * ‖δ‖) := by
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := scaled_bounds fib path hk ops far t ht
  have hsq (x : H) : (W^2) (J x) = J ((W^2) x) := by
    rw [pow_two]
    change W (W (J x)) = J (W (W x))
    rw [hw, hw]
  have hinner (x : H) : |⟪g, x⟫| ≤ ‖g‖ * ‖x‖ := by
    refine abs_le.mpr ⟨?_,real_inner_le_norm g x⟩
    have h := real_inner_le_norm g (-x)
    rw [inner_neg_right, norm_neg] at h
    exact neg_le.mp h
  have hL := (norm_nonneg _).trans (major.first 1 one_pos)
  have hM := (norm_nonneg _).trans (major.second 1 one_pos)
  refine (hinner _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
  refine (weighted_image (major.kernel 1 one_pos) (major.first 1 one_pos)
    (major.second 1 one_pos) _).trans ?_
  rw [hsq, hw, hn, hn, hn]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two)
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg zero_le_two hL))
      (mul_le_mul_of_nonneg_left h₀ hM))).trans_eq ?_
  rw [imageFactor, thirds hk]
  ring

end QuarticField.Surface.CoupledDrift
end
