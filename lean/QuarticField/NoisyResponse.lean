-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinGradient

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.NoisyResponse

open LatticeGibbs.Quartic PinGradient QuarticField.Affine
variable {I : Type} [Fintype I]
variable (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ) (y : I → ℝ)

/-- Increasing the common quadratic coefficient by R - rᵢ and adding
the same amount on the interaction diagonal leaves the law unchanged. -/
def adjusted (R : ℝ) (i j : I) := J i j + if i = j then R - r i else 0

theorem adjust_law (R : ℝ) :
    Cut.volumeLaw (adjusted J r R) h 1 L (R - 6) =
      gibbsMeasure J h r (fun _ => L) := by
  have he : weight (adjusted J r R) h (fun _ => R) (fun _ => L) =
      weight J h r (fun _ => L) := by
    ext φ
    unfold weight logWeight
    congr 1
    have hr (i : I) :
        (∑ j, adjusted J r R i j * φ i * φ j) =
        (∑ j, J i j * φ i * φ j) + (R - r i) * φ i ^ 2 := by
      simp [adjusted, add_mul, ite_mul, Finset.sum_add_distrib, sq, mul_assoc]
    simp_rw [hr]
    rw [Finset.sum_add_distrib, mul_add, add_comm ((1 / 2 : ℝ) * ∑ i, ∑ j, J i j * φ i * φ j),
      ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Cut.volumeLaw, one_pow, mul_one, one_mul,
    show (6 : ℝ) + (R - 6) = R by ring, gibbsMeasure, density, partitionFn, he]

/-- DSS with a nonconstant diagonal, derived from the existing homogeneous
input. The comparison uses the exact same quadratic penalties. -/
theorem dss (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j) (i j : I) :
    Laplace.cov (gibbsMeasure J h r (fun _ => L)) i j ∈ Icc 0 (Surface.pair J r L i j) := by
  let R := ∑ x, |r x|
  have hs (u v) : adjusted J r R u v = adjusted J r R v u := by
    by_cases huv : u = v
    · rw [huv]
    simp [adjusted, huv, Ne.symm huv, sym u v]
  have hn (u v) : 0 ≤ adjusted J r R u v := by
    refine add_nonneg (nn u v) ?_
    split
    · exact sub_nonneg.mpr ((le_abs_self _).trans
        (Finset.single_le_sum (fun x _ => abs_nonneg (r x)) (Finset.mem_univ u)))
    exact le_rfl
  have hd := spin.covariance I (adjusted J r R) 1 L (R - 6) one_pos hl hs hn h i j
  simp only [adjust_law] at hd
  exact hd

def direction (i : I) := k * m i * y i

def source (i : I) := h i + direction m k y i

def posterior :=
  gibbsMeasure J (source h m k y) (move r m k) (fun _ => L)

def e (F : (I → ℝ) → ℝ) := ∫ φ, F φ ∂posterior J h r L m k y

theorem posterior_prob (hl : 0 < L) :
    IsProbabilityMeasure (posterior J h r L m k y) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => hl)

theorem posterior_cov (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j) (i j : I) :
    Laplace.cov (posterior J h r L m k y) i j ∈ Icc 0 (Surface.penalized J r L m k i j) :=
  dss J (source h m k y) (move r m k) L spin hl sym nn i j

/-- The Gaussian normalization is constant in y. Sites of zero mass are
omitted automatically, with no division by their mass. -/
def likelihood (φ : I → ℝ) := Real.exp (-(k/2) * Surface.square m (y - φ))

def convolution := ∫ φ, likelihood m k y φ ∂gibbsMeasure J h r (fun _ => L)

theorem weight_identity (φ : I → ℝ) :
    weight J h r (fun _ => L) φ * likelihood m k y φ =
    Real.exp (-(k/2) * Surface.square m y) *
      weight J (source h m k y) (move r m k) (fun _ => L) φ := by
  unfold likelihood weight logWeight Surface.square
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [add_right_comm, ← add_assoc]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [source, direction, move, Pi.sub_apply]
    ring

theorem convolution_eq (hl : 0 < L) :
    convolution J h r L m k y =
      Real.exp (-(k/2) * Surface.square m y) *
        partitionFn J (source h m k y) (move r m k) (fun _ => L) /
          partitionFn J h r (fun _ => L) := by
  rw [convolution, integral_gibbsMeasure _ _ _ _ (fun _ => hl), gibbsMean]
  simp_rw [weight_identity]
  rw [integral_const_mul]
  rfl

theorem convolution_pos (hl : 0 < L) : 0 < convolution J h r L m k y := by
  rw [convolution_eq J h r L m k y hl]
  exact div_pos (mul_pos (Real.exp_pos _) (partitionFn_pos _ _ _ _ (fun _ => hl)))
    (partitionFn_pos _ _ _ _ (fun _ => hl))

/-- Bayes' formula for a fixed observation, obtained by completing the
square in the finite density. -/
theorem bayes (hl : 0 < L) (F : (I → ℝ) → ℝ) :
    e J h r L m k y F =
      (∫ φ, likelihood m k y φ * F φ ∂gibbsMeasure J h r (fun _ => L)) /
        convolution J h r L m k y := by
  rw [e, posterior, integral_gibbsMeasure _ _ _ _ (fun _ => hl),
    integral_gibbsMeasure _ _ _ _ (fun _ => hl), gibbsMean, gibbsMean,
    convolution_eq J h r L m k y hl]
  simp_rw [← mul_assoc, weight_identity, mul_assoc (Real.exp _)]
  rw [integral_const_mul]
  have h₁ := (partitionFn_pos J h r (fun _ => L) (fun _ => hl)).ne'
  have h₂ := (Real.exp_pos (-(k/2) * Surface.square m y)).ne'
  field_simp

section Variance

variable {F : (I → ℝ) → ℝ} {b : I → ℝ} {B : ℝ}

omit [Fintype I] in
theorem cov_symm (μ : Measure (I → ℝ)) (G H : (I → ℝ) → ℝ) :
    cov μ G H = cov μ H G := by
  unfold cov
  rw [mul_comm (∫ x, G x ∂μ)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- Linear variance as a finite double sum, in the orientation used by
the second derivative of the log partition function. -/
theorem linear_variance (hl : 0 < L) (b : I → ℝ) :
    let μ := gibbsMeasure J h r (fun _ => L)
    cov μ (Laplace.M b) (Laplace.M b) = ∑ j, b j * Laplace.row μ b j := by
  let l := fun _ : I => L
  let μ := gibbsMeasure J h r l
  have hi := coord_int J h r l (fun _ => hl)
  have hp (i : I) : Integrable (fun φ => φ i * Laplace.M b φ) μ := by
    simp only [Laplace.M, Finset.mul_sum]
    refine integrable_finsetSum _ fun j _ => ?_
    simpa only [mul_left_comm (b j)] using
      (integrable_pair J h r l (fun _ => hl) i j).const_mul (b j)
  dsimp only
  rw [linear_cov b μ hi hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cov_symm, linear_cov b μ hi (fun i => integrable_pair J h r l (fun _ => hl) i j)]
  rfl

/-- Association of the two increasing envelopes M+F and M-F gives
Var(F) ≤ Var(M), including for signed bounded observables. -/
theorem variance_le (hl : 0 < L) (nn : ∀ i j, 0 ≤ J i j)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F b) :
    let μ := gibbsMeasure J h r (fun _ => L)
    cov μ F F ≤ ∑ j, b j * Laplace.row μ b j := by
  let l := fun _ : I => L
  let μ := gibbsMeasure J h r l
  let M := Laplace.M b
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J h r l (fun _ => hl)
  have assoc : Association.Related μ μ := Association.uncut nn (fun _ => hl) le_rfl
  have hf := hF.continuous.measurable
  have hi : Integrable F μ := Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
  have hi2 : Integrable (fun φ => F φ * F φ) μ :=
    hi.mul_bdd hf.aestronglyMeasurable (c := B)
      (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
  have hm : Measurable M := by unfold M Laplace.M; fun_prop
  have hj : Integrable M μ :=
    integrable_finsetSum _ fun i _ => (coord_int J h r l (fun _ => hl) i).const_mul (b i)
  have hj2 : Integrable (fun φ => M φ * M φ) μ := by
    simpa only [map_mul, Laplace.slope_eq, M] using
      integrable_eval J h r l (fun _ => hl) (Affine.slope b 0 * Affine.slope b 0)
  have hp : Monotone (fun φ => M φ + F φ) := by
    intro x y hxy
    have hd : -(M y - M x) ≤ F y - F x := (abs_le.mp (hF.ordered hxy)).1
    linarith only [hd]
  have hn : Monotone (fun φ => M φ - F φ) := by
    intro x y hxy
    have hd : F y - F x ≤ M y - M x := (abs_le.mp (hF.ordered hxy)).2
    linarith only [hd]
  have he (φ) : (M φ + F φ) * (M φ - F φ) = M φ * M φ - F φ * F φ := by ring
  have ht := assoc.fkg (f := fun φ => M φ + F φ) (g := fun φ => M φ - F φ)
    (hm.add hf) (hm.sub hf) hp hn (hj.add hi) (hj.sub hi)
    (by simp only [he]; exact hj2.sub hi2)
  simp_rw [he] at ht
  rw [integral_add hj hi, integral_sub hj hi, integral_sub hj2 hi2] at ht
  dsimp only
  rw [← linear_variance J h r L hl b]
  change cov μ F F ≤ cov μ M M
  unfold cov
  linarith only [ht]

end Variance

section Estimates
variable {F : (I → ℝ) → ℝ} {B C : ℝ}

/-- The conditional variance in integral form, centered at the posterior
mean. This version can be integrated over observations directly. -/
theorem centered_eq (hl : 0 < L) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B) :
    let μ := posterior J h r L m k y
    (∫ φ, (F φ - e J h r L m k y F)^2 ∂μ) = cov μ F F := by
  let μ := posterior J h r L m k y
  let a := e J h r L m k y F
  let _ : IsProbabilityMeasure μ := posterior_prob J h r L m k y hl
  have hi : Integrable F μ := Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
  have h2 : Integrable (fun φ => F φ * F φ) μ :=
    hi.mul_bdd hf.aestronglyMeasurable (c := B)
      (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
  have he (φ) : (F φ - a)^2 = F φ * F φ - (2*a)*F φ + a^2 := by ring
  change (∫ φ, (F φ - a)^2 ∂μ) = cov μ F F
  simp_rw [he]
  rw [integral_add (h2.sub' (hi.const_mul _)) (integrable_const _), integral_sub h2 (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, cov]
  change (∫ φ, F φ * F φ ∂μ) - 2*a*a + a^2 = (∫ φ, F φ * F φ ∂μ) - a*a
  ring

theorem posterior_row (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C) (i : I) :
    Laplace.row (posterior J h r L m k y) (fun j => C * m j) i ≤
      C * Surface.row m (Surface.penalized J r L m k) i := by
  rw [Laplace.row, Surface.row, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc, Surface.penalized, Surface.pair_symm _ _ _ i j]
  exact mul_le_mul_of_nonneg_left (posterior_cov J h r L m k y spin hl sym nn j i).2
    (mul_nonneg hC (hm j))

theorem form_const (G : I → I → ℝ) (C : ℝ) :
    Surface.form m G (fun _ => C) =
      ∑ i, C * m i * (C * Surface.row m G i) := by
  simp only [Surface.form, Surface.row, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- First inequality of the conditional variance estimate, with no row
assumption and no division by the mass of an unobserved coordinate. -/
theorem variance_form (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) :
    (∫ φ, (F φ - e J h r L m k y F)^2 ∂posterior J h r L m k y) ≤
      Surface.form m (Surface.penalized J r L m k) (fun _ => C) := by
  rw [centered_eq J h r L m k y hl hF.continuous.measurable hb, form_const]
  refine (variance_le J (source h m k y) (move r m k) L hl nn hb hF).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (posterior_row J h r L m k y spin hl sym nn hm hC i) (mul_nonneg hC (hm i))

theorem form_const_le {G : I → I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hr : ∀ i, m i ≠ 0 → Surface.row m G i ≤ 2/k) (C : ℝ) :
    Surface.form m G (fun _ => C) ≤ 2 * Surface.square m (fun _ => C) / k := by
  rw [form_const, Surface.square, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : m i = 0
  · simp [hi]
  exact (show C * m i * (C * Surface.row m G i) =
    (m i * C^2) * Surface.row m G i by ring).trans_le
    ((mul_le_mul_of_nonneg_left (hr i hi) (mul_nonneg (hm i) (sq_nonneg C))).trans_eq (by ring))

theorem variance_bound (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.penalized J r L m k) i ≤ 2/k)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) :
    (∫ φ, (F φ - e J h r L m k y F)^2 ∂posterior J h r L m k y) ≤
      2 * Surface.square m (fun _ => C) / k :=
  (variance_form J h r L m k y spin hl sym nn hm hC hb hF).trans (form_const_le m k hm hr C)

/-- A representative of the weighted gradient. Multiplication by the
mass gives the ordinary partial derivative, even at zero-mass sites. -/
def gradient (F : (I → ℝ) → ℝ) (i : I) :=
  k * cov (posterior J h r L m k y) (fun φ => φ i) F

theorem e_deriv [DecidableEq I] (hl : 0 < L) (hf : Measurable F)
    (hb : ∀ φ, |F φ| ≤ B) (i : I) :
    HasDerivAt (fun t => e J h r L m k (Cut.addField y i t) F)
      (m i * gradient J h r L m k y F i) 0 := by
  let g := fun j => if j = i then k * m i else 0
  have he (t : ℝ) : source h m k (Cut.addField y i t) = move (source h m k y) g t := by
    ext j
    by_cases hj : j = i
    · subst j; simp [source, direction, move, g, Cut.addField]; ring
    simp [source, direction, move, g, Cut.addField, hj]
  have hd := PinGradient.response J (source h m k y) (move r m k) (fun _ => L) g
    (fun _ => hl) hf hb 0
  have h0 : move (source h m k y) g 0 = source h m k y := by ext; simp [move]
  simp only [e, posterior, he, gradient]
  refine hd.congr_deriv ?_
  simp [h0, g, ite_mul]
  ring

theorem gradient_row (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) (i : I) :
    |gradient J h r L m k y F i| ≤ k * (C * Surface.row m (Surface.penalized J r L m k) i) := by
  rw [gradient, abs_mul, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left ((cov_le_row J (source h m k y) (move r m k) (fun _ => L)
    nn (fun _ => hl) hF.continuous.measurable hb hF i).trans
      (posterior_row J h r L m k y spin hl sym nn hm hC i)) hk.le

theorem gradient_bound (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.penalized J r L m k) i ≤ 2/k)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) (i : I) (hi : m i ≠ 0) :
    |gradient J h r L m k y F i| ≤ 2 * C :=
  (gradient_row J h r L m k y spin hl sym nn hk hm hC hb hF i).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr i hi) hC) hk.le).trans_eq
      (by field_simp))

theorem gradient_square (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.penalized J r L m k) i ≤ 2/k)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) :
    Surface.square m (gradient J h r L m k y F) ≤ 4 * Surface.square m (fun _ => C) := by
  rw [Surface.square, Surface.square, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : m i = 0
  · simp [hi]
  have hg := gradient_bound J h r L m k y spin hl sym nn hk hm hC hr hb hF i hi
  have hs := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hs
  exact (mul_le_mul_of_nonneg_left hs (hm i)).trans_eq (by ring)

end Estimates

section Hessian
variable (v : I → ℝ)

omit [Fintype I] in
theorem source_move (t : ℝ) :
    source h m k (move y v t) = move (source h m k y) (direction m k v) t := by
  ext i
  unfold source direction move
  ring

/-- Directional response of any bounded observable to a change of the
entire observation vector. -/
theorem e_direction (hl : 0 < L) {F : (I → ℝ) → ℝ} (hf : Measurable F)
    {B : ℝ} (hb : ∀ φ, |F φ| ≤ B) (t : ℝ) :
    HasDerivAt (fun u => e J h r L m k (move y v u) F)
      (∑ i, m i * v i * gradient J h r L m k (move y v t) F i) t := by
  simp only [e, gradient, posterior, source_move]
  refine (PinGradient.response J (source h m k y) (move r m k) (fun _ => L)
    (direction m k v) (fun _ => hl) hf hb t).congr_deriv ?_
  exact Finset.sum_congr rfl fun i _ => by unfold direction; ring

theorem neg_log_eq (hl : 0 < L) :
    -Real.log (convolution J h r L m k y) =
      k/2 * Surface.square m y + Real.log (partitionFn J h r (fun _ => L)) -
        Real.log (partitionFn J (source h m k y) (move r m k) (fun _ => L)) := by
  have h₁ := partitionFn_pos J h r (fun _ => L) (fun _ => hl)
  have h₂ := partitionFn_pos J (source h m k y) (move r m k) (fun _ => L) (fun _ => hl)
  rw [convolution_eq J h r L m k y hl, Real.log_div (mul_pos (Real.exp_pos _) h₂).ne' h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' h₂.ne', Real.log_exp]
  ring

theorem quadratic_deriv (t : ℝ) :
    HasDerivAt (fun u => k/2 * Surface.square m (move y v u))
      (Laplace.M (direction m k v) (move y v t)) t := by
  have hd (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun u => m i * (move y v u i)^2) (2 * m i * v i * move y v t i) t := by
    have ha := ((hasDerivAt_id' t).mul_const (v i)).const_add (y i)
    refine ((ha.fun_pow 2).const_mul (m i)).congr_deriv ?_
    unfold move
    ring
  refine ((HasDerivAt.fun_sum hd).const_mul (k/2)).congr_deriv ?_
  rw [Laplace.M, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold direction; ring

theorem linear_deriv (t : ℝ) :
    HasDerivAt (fun u => Laplace.M (direction m k v) (move y v u))
      (k * Surface.square m v) t := by
  have hd (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun u => direction m k v i * move y v u i) (k * (m i * (v i)^2)) t := by
    have ha := ((hasDerivAt_id' t).mul_const (v i)).const_add (y i)
    refine (ha.const_mul (direction m k v i)).congr_deriv ?_
    unfold direction
    ring
  rw [Surface.square, Finset.mul_sum]
  exact HasDerivAt.fun_sum hd

theorem direction_form (μ : Measure (I → ℝ)) :
    (∑ j, direction m k v j * Laplace.row μ (direction m k v) j) =
      k^2 * Surface.form m (Laplace.cov μ) v := by
  simp only [Laplace.row, Surface.form, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold direction
    ring

/-- First derivative of the actual negative log convolution, with the
log partition derivative written as a linear posterior expectation. -/
theorem neg_log_deriv (hl : 0 < L) (t : ℝ) :
    HasDerivAt (fun u => -Real.log (convolution J h r L m k (move y v u)))
      (Laplace.M (direction m k v) (move y v t) -
        Laplace.average J (source h m k y) (move r m k) (fun _ => L) (direction m k v) t) t := by
  simp_rw [neg_log_eq J h r L m k _ hl, source_move]
  exact ((quadratic_deriv m k y v t).add_const _).sub
    (Laplace.log_deriv J (source h m k y) (move r m k) (fun _ => L) (direction m k v)
      (fun _ => hl) t)

/-- Differentiate the first derivative at every point on the line.
Both derivatives are certified, so the formula is meaningful without
any separate differentiability hypothesis. -/
theorem hessian_at (hl : 0 < L) (t : ℝ) :
    HasDerivAt (deriv (fun u => -Real.log (convolution J h r L m k (move y v u))))
      (k * Surface.square m v - k^2 *
        Surface.form m (Laplace.cov (posterior J h r L m k (move y v t))) v) t := by
  rw [funext (fun u => (neg_log_deriv J h r L m k y v hl u).deriv)]
  have ha := Laplace.average_deriv J (source h m k y) (move r m k) (fun _ => L)
    (direction m k v) (fun _ => hl) t
  rw [direction_form] at ha
  rw [posterior, source_move]
  exact (linear_deriv m k y v t).sub ha

/-- The weighted Hessian of -log p at y applied twice to v. -/
theorem hessian (hl : 0 < L) :
    deriv (deriv (fun t => -Real.log (convolution J h r L m k (move y v t)))) 0 =
      k * Surface.square m v -
        k^2 * Surface.form m (Laplace.cov (posterior J h r L m k y)) v := by
  have hz : move y v 0 = y := by ext; simp [move]
  simpa only [hz] using (hessian_at J h r L m k y v hl 0).deriv

end Hessian

section Layer

/-- The two estimates used before applying the fibre inequality. The
gradient is a weighted representative, while the ordinary partial
derivative vanishes unconditionally off the layer. -/
structure Bounds (J : I → I → ℝ) (h r : I → ℝ) (L : ℝ) (m : I → ℝ) (k : ℝ)
    (F : (I → ℝ) → ℝ) (C : ℝ) : Prop where
  variance : ∀ y, (∫ φ, (F φ - e J h r L m k y F)^2 ∂posterior J h r L m k y) ≤
    2 * Surface.square m (fun _ => C) / k
  partialAt : ∀ y i, HasDerivAt (fun t => e J h r L m k (Cut.addField y i t) F)
    (m i * gradient J h r L m k y F i) 0
  partialBound : ∀ y i, |m i * gradient J h r L m k y F i| ≤ 2 * C * m i
  normSq : ∀ y, Surface.square m (gradient J h r L m k y F) ≤
    4 * Surface.square m (fun _ => C)

variable {F : (I → ℝ) → ℝ} {B C : ℝ}

theorem Bounds.lip {J : I → I → ℝ} {h r m : I → ℝ} {L k : ℝ}
    (est : Bounds J h r L m k F C) :
    CoordLip (fun y => e J h r L m k y F) (fun i => 2 * C * m i) :=
  CoordLip.of_zero fun y i => ⟨_, est.partialAt y i, est.partialBound y i⟩

theorem e_bounded (hl : 0 < L) (hb : ∀ φ, |F φ| ≤ B) :
    |e J h r L m k y F| ≤ B := by
  have := posterior_prob J h r L m k y hl
  simpa only [e, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := posterior J h r L m k y)
      (f := F) (C := B) (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hb φ))

theorem bounds (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.penalized J r L m k) i ≤ 2/k)
    (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F (fun i => C * m i)) :
    Bounds J h r L m k F C := by
  refine ⟨fun y => variance_bound J h r L m k y spin hl sym nn hm hC hr hb hF,
    fun y => e_deriv J h r L m k y hl hF.continuous.measurable hb, ?_,
    fun y => gradient_square J h r L m k y spin hl sym nn hk hm hC hr hb hF⟩
  intro y i
  by_cases hi : m i = 0
  · simp [hi]
  rw [abs_mul, abs_of_nonneg (hm i), mul_comm (2*C)]
  exact mul_le_mul_of_nonneg_left
    (gradient_bound J h r L m k y spin hl sym nn hk hm hC hr hb hF i hi) (hm i)

/-- A function of just the pins, read on a configuration of all spins. -/
def onLayer (f : (Fixed m → ℝ) → ℝ) (φ : I → ℝ) := f (fun i => φ i.val)

omit [Fintype I] in
theorem lift_lip {f : (Fixed m → ℝ) → ℝ} (hf : CoordLip f (fun i => C * m i.val)) :
    CoordLip (onLayer m f) (fun i => C * m i) := by
  intro x i t
  let z : Fixed m → ℝ := fun j => x j.val
  by_cases hi : m i = 0
  · have he : (fun j : Fixed m => Cut.addField x i t j.val) = z := by
      ext j
      have hn : j.val ≠ i := fun eq => j.property (eq.symm ▸ hi)
      simp [Cut.addField, z, hn]
    simp only [onLayer, he, hi, mul_zero, zero_mul]
    change |f z - f z| ≤ 0
    simp
  let s : Fixed m := ⟨i, hi⟩
  let _ : DecidableEq (Fixed m) := fun a b => Classical.propDecidable (a = b)
  have he : (fun j : Fixed m => Cut.addField x i t j.val) = Cut.addField z s t := by
    ext j
    have iff : j.val = i ↔ j = s := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [Cut.addField, iff, z]
  unfold onLayer
  rw [he]
  exact hf z s t

theorem layer_bounds (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (hC : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.penalized J r L m k) i ≤ 2/k)
    {f : (Fixed m → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ B)
    (hf : CoordLip f (fun i => C * m i.val)) :
    Bounds J h r L m k (onLayer m f) C :=
  bounds J h r L m k spin hl sym nn hk hm hC hr
    (fun φ => hb (fun i => φ i.val)) (lift_lip m hf)

theorem row_two {A : ℝ} (hk : 0 < k) (large : A ≤ Real.sqrt k) :
    1/k + A * Real.sqrt k / k^2 ≤ 2/k := by
  have hs := (mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg k)).trans_eq
    (Real.mul_self_sqrt hk.le)
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right hs (sq_nonneg k))).trans_eq
    (by field_simp; ring)

/-- Direct composition with the zero-pin collar bound and the surface
row estimate on the torus. The original and posterior laws share h. -/
theorem torus_bounds {n s : ℕ} (spin : Inputs.SpinInequalities) (p : Parameters)
    (h : Torus n s → ℝ) {m ρ : Torus n s → ℝ} {c D U A : ℝ}
    (geom : Surface.Layer m ρ c D) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (hk : 0 < k) (large : A ≤ Real.sqrt k)
    (hr : ∀ i, m i ≠ 0 → Surface.row m (Surface.torusPair p m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    {G : (Free m → ℝ) → ℝ} (hb : ∀ φ, |G φ| ≤ B)
    (hG : CoordLip G (fun _ => C * mesh n ^ 3)) :
    Bounds (interaction n adj) h (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
      m k (onLayer m (layerMean p m h G)) (24 * C * U / c) := by
  have hc := geom.pos
  exact layer_bounds (interaction n adj) h (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
    m k spin (mul_pos p.positive (pow_pos (mesh_pos n) _)) (Cut.bonds_symm n)
    (Cut.bonds_nonneg n) hk geom.nonneg (by positivity)
    (fun i hi => (hr i hi).trans (row_two k hk large)) (layer_bounded p h hb)
    (layer_lip spin p h geom hU hC collar hG.continuous.measurable hb hG)

end Layer

section Support
open Surface

/-- Restrict the mass, direction and kernels to the observed coordinates
only when applying a weighted matrix estimate. -/
def onPins (v : I → ℝ) (i : Fixed m) := v i.val
def onPairs (G : I → I → ℝ) (i j : Fixed m) := G i.val j.val

theorem sum_onPins (a : I → ℝ) (hz : ∀ i, m i = 0 → a i = 0) :
    (∑ i, a i) = ∑ i : Fixed m, a i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => m i = 0) a,
    Finset.sum_eq_zero (fun i _ => hz _ i.property), zero_add]

theorem sum_onPairs (a : I → I → ℝ) (hz : ∀ i j, m i = 0 ∨ m j = 0 → a i j = 0) :
    (∑ i, ∑ j, a i j) = ∑ i : Fixed m, ∑ j : Fixed m, a i.val j.val := by
  rw [sum_onPins m (fun i => ∑ j, a i j) (fun i hi =>
    Finset.sum_eq_zero (fun j _ => hz i j (.inl hi)))]
  exact Finset.sum_congr rfl fun i _ => sum_onPins m _ (fun j hj => hz _ j (.inr hj))

theorem square_onPins (v : I → ℝ) : square m v = square (onPins m m) (onPins m v) :=
  sum_onPins m (fun i => m i * v i ^ 2) (fun i hi => by simp [hi])

theorem row_onPins (G : I → I → ℝ) (i : Fixed m) :
    row m G i.val = row (onPins m m) (onPairs m G) i :=
  sum_onPins m (fun j => m j * G i.val j) (fun j hj => by simp [hj])

theorem form_onPins (G : I → I → ℝ) (v : I → ℝ) :
    form m G v = form (onPins m m) (onPairs m G) (onPins m v) :=
  sum_onPairs m (fun i j => m i * m j * (G i j * v i * v j))
    (fun i j h => by rcases h with hi | hj <;> simp [*])

theorem energy_onPins (G : I → I → ℝ) (v : I → ℝ) :
    energy m G v = energy (onPins m m) (onPairs m G) (onPins m v) :=
  sum_onPairs m (fun i j => m i * m j * (G i j * (v i - v j)^2))
    (fun i j h => by rcases h with hi | hj <;> simp [*])

variable (v : I → ℝ) {A : ℝ}

/-- The surface Hessian inequality for the actual convolution, assuming
the sharp row bound only where the mass is nonzero. -/
theorem hessian_lower (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2) :
    -A * Real.sqrt k * square m v + k^2 / 4 * energy m (penalized J r L m k) v ≤
      deriv (deriv (fun t => -Real.log (convolution J h r L m k (move y v t)))) 0 := by
  rw [hessian J h r L m k y v hl, square_onPins, energy_onPins, form_onPins]
  have hc := posterior_cov J h r L m k y spin hl sym nn
  refine weighted_hessian (m := onPins m m) (G := onPairs m (penalized J r L m k))
    hk (fun i => hm i.val)
    (fun i j => pair_symm J (move r m k) L i.val j.val)
    (fun i j => (hc i.val j.val).1) (fun i j => (hc i.val j.val).2) ?_ _
  intro i
  rw [← row_onPins]
  exact hr i.val i.property

/-- A fibre only partitions actual pins. Neither unobserved sites nor
their labels enter the patch-mass or close-pair hypotheses. -/
theorem fibre_hessian (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J r L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    {P : Type*} (patch : Fixed m → P) {b d : ℝ} (hd : 0 ≤ d)
    (hmass : ∀ i, b / k^2 ≤ row (onPins m m) (samePatch patch) i)
    (hnear : ∀ i j, patch i = patch j → d*k ≤ penalized J r L m k i.val j.val)
    (hv : ∀ i, ∑ j : Fixed m, m j.val * samePatch patch i j * v j.val = 0) :
    (b*d*k/2 - A * Real.sqrt k) * square m v ≤
      deriv (deriv (fun t => -Real.log (convolution J h r L m k (move y v t)))) 0 := by
  rw [hessian J h r L m k y v hl, square_onPins, form_onPins]
  have hc := posterior_cov J h r L m k y spin hl sym nn
  refine patch_coercivity (G := onPairs m (penalized J r L m k)) hk (fun i => hm i.val)
    (fun i j => pair_symm J (move r m k) L i.val j.val)
    (fun i j => (hc i.val j.val).1) (fun i j => (hc i.val j.val).2) ?_
    patch hd hmass hnear hv
  intro i
  rw [← row_onPins]
  exact hr i.val i.property

end Support

section Resampling

/-- The likelihood changes only the observed sites. For every fixed
configuration z, the conditional law on the free spins is unchanged. -/
theorem free_law (z : Fixed m → ℝ) :
    let A := fun i => m i = 0
    Split.law A J (source h m k y) (move r m k) (fun _ => L) z =
      Split.law A J h r (fun _ => L) z := by
  let A := fun i => m i = 0
  have hs : Split.source A J (source h m k y) z = Split.source A J h z := by
    ext i
    have hi : m i.val = 0 := i.property
    simp [Split.source, source, direction, hi]
  have hr : Split.left A (move r m k) = Split.left A r := by
    ext i
    have hi : m i.val = 0 := i.property
    simp [Split.left, move, hi]
  change Split.law A _ _ _ _ _ = Split.law A _ _ _ _ _
  rw [Split.law, Split.law, hs, hr]

/-- The same noisy mean is obtained by averaging the original observable
or its everywhere-defined conditional expectation at the pins. -/
theorem resample_mean (hl : 0 < L) (sym : ∀ i j, J i j = J j i)
    {G : (Free m → ℝ) → ℝ} (hg : Measurable G) {B : ℝ} (hb : ∀ φ, |G φ| ≤ B) :
    let A := fun i => m i = 0
    e J h r L m k y (fun φ => G (Split.left A φ)) =
      e J h r L m k y (onLayer m (fun z => ∫ x, G x ∂Split.law A J h r (fun _ => L) z)) := by
  let A := fun i => m i = 0
  have ht := Split.resample A J (source h m k y) (move r m k) (fun _ => L)
    sym (fun _ => hl) (F := fun φ => G (Split.left A φ)) (hg.comp (Split.left_measurable A))
    (fun φ => hb (Split.left A φ))
  refine ht.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
  have he := free_law J h r L m k y (Split.right A φ)
  simp only [Split.kernel, (Split.projections A _ _).1]
  exact congrArg (fun μ : Measure (Free m → ℝ) => ∫ x, G x ∂μ) he

end Resampling

end QuarticField.NoisyResponse
end
