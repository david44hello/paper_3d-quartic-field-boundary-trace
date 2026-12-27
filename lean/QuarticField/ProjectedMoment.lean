-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.JointPredictor
public import QuarticField.SurfaceNet
public import QuarticField.GridBumps
public import QuarticField.GridLayer
public import QuarticField.ProjectNoise
public import QuarticField.TorusRow
public import QuarticField.PairConsequences
public import QuarticField.PairLemma
public import QuarticField.SignedEnergy
public import QuarticField.NoisyLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
namespace QuarticField.ProjectedMoment
open GridSurface JointPredictor Surface QuarticField.Geometry Denoise

variable {n s : ℕ} {p : Parameters} {C D c r c₀ : ℝ}

def meanCost (p : Parameters) (s : ℕ) (C : ℝ) :=
  (1 + C * (side s : ℝ)^3) * |p.field|

def pairCost (p : Parameters) (s : ℕ) (C : ℝ) :=
  C + (meanCost p s C)^2 * Surface.R s

/-- Integrate the constant field from zero, using the fixed-side
susceptibility bound on the entire signed interpolation. -/
theorem mean_bound (spin : Inputs.SpinInequalities) (hc : PairControl p n s C)
    (i : Torus n s) :
    |Cut.spinMean (periodic p n s).toMeasure i| ≤ meanCost p s C := by
  let f := fun t => Cut.spinMean (Laplace.fieldLaw p n s (Laplace.constant n s t)) i
  have hi : susceptibility p n s ≤ 1 + C * (side s : ℝ)^3 :=
    ReferencePair.chi_le (p := p) p.mass hc.difference
  have he (t : ℝ) : Affine.move 0 (fun _ : Torus n s => mesh n^3) t =
      Laplace.constant n s t := by ext; simp [Affine.move, Laplace.constant, mul_comm]
  have hz : f 0 = 0 := by
    have h := Cut.flip_mean (interaction n (@adj (ZMod (period n s)) _)) 0
      (p.bare n) (mesh_pos n) p.positive i
    rw [neg_zero] at h
    unfold f Laplace.fieldLaw
    rw [show Laplace.constant n s 0 = 0 by ext; simp [Laplace.constant]]
    linarith only [h]
  have h := Laplace.increment (f := f) (t := p.field) (C := 1 + C * (side s : ℝ)^3)
  rw [show (periodic p n s).toMeasure =
      Laplace.fieldLaw p n s (Laplace.constant n s p.field) from
      Laplace.periodic_eq p n s p.field]
  change |f p.field| ≤ _
  rw [← sub_zero (f p.field), ← hz]
  apply h
  intro u _
  let g := fun _ : Torus n s => mesh n^3
  have hd := Laplace.coordinate_deriv (interaction n adj) 0 (fun _ => diagonal p n)
    (fun _ => p.coupling * mesh n^3) g (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) u i
  simp only [Laplace.shifted, g, he] at hd
  refine ⟨Laplace.row (Laplace.fieldLaw p n s (Laplace.constant n s u)) g i, hd, ?_⟩
  rw [abs_of_nonneg (Laplace.row_nn (Laplace.positive spin _ _)
    (show 0 ≤ g from fun _ => (pow_pos (mesh_pos n) 3).le) i)]
  exact (Laplace.chi_bound spin p _ (fun _ => le_rfl) i).trans hi

/-- Second moments at the actual field, including the product of the means. -/
theorem pair_bound (spin : Inputs.SpinInequalities) (hc : PairControl p n s C)
    (ha : mesh n ≤ 1) (i j : Torus n s) :
    (∫ φ, φ i * φ j ∂(periodic p n s).toMeasure) ≤
      pairCost p s C / (distance i j + mesh n) := by
  let μ := (periodic p n s).toMeasure
  have hd : Laplace.cov μ i j ≤ base p n s i j := by
    unfold μ
    rw [show (periodic p n s).toMeasure =
        Laplace.fieldLaw p n s (Laplace.constant n s p.field) from
        Laplace.periodic_eq p n s p.field]
    exact (spin.covariance _ (interaction n adj) _ _ (p.bare n) (mesh_pos n) p.positive
      (Cut.bonds_symm n) (Cut.bonds_nonneg n) (Laplace.constant n s p.field) i j).2
  have h1 : Cut.spinMean μ i * Cut.spinMean μ j ≤ (meanCost p s C)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul (mean_bound spin hc _) (mean_bound spin hc _) (abs_nonneg _)
      ((abs_nonneg _).trans (mean_bound spin hc i))
  have ht : 0 < distance i j + mesh n := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mesh_pos n)
  unfold Laplace.cov at hd
  have h2 : (∫ φ, φ i * φ j ∂μ) ≤ base p n s i j + (meanCost p s C)^2 :=
    (sub_le_iff_le_add.mp hd).trans (add_le_add le_rfl h1)
  rw [le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_right h2 ht.le).trans ?_
  rw [add_mul]
  exact add_le_add (hc.bound i j)
    (mul_le_mul_of_nonneg_left (Surface.diameter i j ha) (sq_nonneg _))

section LocalRow
variable {I : Type} [Fintype I] {m δ : I → ℝ} {a b : ℝ}

/-- Apply the existing quadratic-growth summation on a ball, discarding
all points outside it before summing the reciprocal kernel. -/
theorem local_sum (ha : 0 < a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hm : ∀ i, 0 ≤ m i) (hd : ∀ i, a ≤ δ i)
    (hg : ∀ t, a ≤ t → ballMass m δ t ≤ D*t^2) :
    (∑ i, if δ i ≤ b then m i / δ i else 0) ≤ 2*D*b := by
  let P := fun i => δ i ≤ b
  have hmass (t) (ht : a ≤ t) (_ : t ≤ b) :
      ballMass (fun i : Subtype P => m i.val) (fun i => δ i.val) t ≤ D*t^2 := by
    have hu := hg t ht
    rw [ballMass, Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype P] at hu
    rw [ballMass, Finset.sum_filter]
    refine (le_add_of_nonneg_right ?_).trans hu
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact hm _
    exact le_rfl
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have hz (i : {i // ¬P i}) : ¬δ i.val ≤ b := i.property
  have hy (i : Subtype P) : δ i.val ≤ b := i.property
  simp only [hz, hy, ite_true, ite_false, Finset.sum_const_zero, add_zero]
  exact linear_sum ha hab hD (fun i => hd i.val) hy hmass

end LocalRow

def localKernel (n s : ℕ) (M b : ℝ) (i j : Torus n s) :=
  if distance i j + mesh n ≤ b then M / (distance i j + mesh n) else 0

theorem local_row {m ρ : Torus n s → ℝ} {M b : ℝ}
    (layer : Surface.Layer m ρ c D) (hM : 0 ≤ M) (hb : mesh n ≤ b) (i : Torus n s) :
    row m (localKernel n s M b) i ≤ M * (2*D*b) := by
  have hs := local_sum (mesh_pos n) hb layer.nn layer.nonneg
    (δ := fun j => distance i j + mesh n)
    (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) (layer.growth i)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs hM)
  rw [row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : distance i j + mesh n ≤ b
  · simp only [localKernel, hj, ite_true]; ring
  simp [localKernel, hj]

theorem local_form {m ρ : Torus n s → ℝ} {M b : ℝ}
    (layer : Surface.Layer m ρ c D) (hM : 0 ≤ M) (hb : mesh n ≤ b) (v : Torus n s → ℝ) :
    form m (localKernel n s M b) v ≤ M * (2*D*b) * square m v := by
  let K := localKernel n s M b
  have hs (i j) : K i j = K j i := by simp only [K, localKernel, Geometry.distance_symm i j]
  have hn (i j) : 0 ≤ K i j := by
    unfold K localKernel
    split
    · exact div_nonneg hM (add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le)
    exact le_rfl
  have hp : 0 ≤ energy m K v := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (layer.nonneg i) (layer.nonneg j)) (mul_nonneg (hn i j) (sq_nonneg _))
  rw [energy_identity m hs, sub_nonneg] at hp
  rw [mul_comm]
  exact (le_of_mul_le_mul_left hp two_pos).trans
    (diagonal_bound layer.nonneg (local_row layer hM hb) v)

variable {S : Set Space} {ρ : Torus n s → ℝ}

/-- A bump supported at scale r has second moment at most a constant
times r times its own discrete squared norm. No division by a possibly
small observed mass enters this estimate. -/
theorem one_smear (hS : IsCompact S) (spin : Inputs.SpinInequalities)
    (hc : PairControl p n s C) (layer : Surface.Layer (masses S s n) ρ c D)
    (N : SurfaceNet S r c₀) (ha : mesh n ≤ 1) (hr : mesh n ≤ r) (i : Fin N.d) :
    let μ := (periodic p n s).toMeasure
    let u := smears hS s (N.b i) n
    Integrable (fun φ => Infrared.smear u φ ^ 2) μ ∧
      (∫ φ, Infrared.smear u φ ^ 2 ∂μ) ≤
        pairCost p s C * (2*D*(20*r)) * gridVariance hS s (N.b i) n := by
  intro μ u
  let m := masses S s n
  let v := fun x => N.b i (projection n s hS x)
  have hm (x) : 0 ≤ m x := layer.nonneg x
  have hv (x) : 0 ≤ v x := N.nonneg i _
  have hM : 0 ≤ pairCost p s C :=
    add_nonneg hc.nn (mul_nonneg (sq_nonneg _) (zero_le_one.trans (R_one s)))
  have hpair (x y) : Integrable (fun φ => φ x * φ y) μ :=
    LatticeGibbs.Quartic.integrable_pair _ _ _ _ (fun _ =>
      mul_pos p.positive (pow_pos (mesh_pos n) _)) x y
  obtain ⟨hi, he⟩ := Infrared.second μ hpair u
  refine ⟨hi, he.trans_le (le_trans ?_
    (local_form layer hM (b := 20*r) (by linarith [mesh_pos n]) v))⟩
  unfold Infrared.form Infrared.corr form
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  change m x * v x * ((∫ φ, φ x * φ y ∂μ) * (m y * v y)) ≤
    m x * m y * (localKernel n s (pairCost p s C) (20*r) x y * v x * v y)
  by_cases hx : m x = 0
  · simp [hx]
  by_cases hy : m y = 0
  · simp [hy]
  by_cases hx' : v x = 0
  · simp [hx']
  by_cases hy' : v y = 0
  · simp [hy']
  have hxy := GridBumps.bump_distance hS hr hx hy
    ((N.near (i := i) hx').trans (by linarith [N.pos])) (N.near (i := i) hy')
  rw [localKernel, ite_eq_left hxy]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pair_bound spin hc ha x y) (mul_nonneg (hm y) (hv y)))
    (mul_nonneg (hm x) (hv x))).trans_eq (by ring)

section Clean

/-- Bump coordinates are unnormalized inner products. For disjoint
bumps the denominator is the squared norm of the corresponding row. -/
def projectedSq {d : ℕ} (V z : Vec d) : ℝ := ∑ i, (z i)^2 / V i

theorem projectedSq_measurable {d : ℕ} (V : Vec d) : Measurable (projectedSq V) := by
  unfold projectedSq
  fun_prop

def factors {d : ℕ} (hS : IsCompact S) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (n : ℕ) : Vec d := fun i => gridVariance hS s (f (j i)) n

theorem variance_nonneg (hS : IsCompact S) (s : ℕ) (b : Test) (n : ℕ) :
    0 ≤ gridVariance hS s b n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (masses_nonneg _ _ _ i) (sq_nonneg _)

theorem grid_moment (hS : IsCompact S) (spin : Inputs.SpinInequalities)
    (hc : PairControl p n s C) (layer : Surface.Layer (masses S s n) ρ c D)
    (N : SurfaceNet S r c₀) (ha : mesh n ≤ 1) (hr : mesh n ≤ r)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i) :
    let μ := (periodic p n s).toMeasure
    let Z := gridVector hS s f j n
    let V := factors hS s f j n
    Integrable (fun φ => projectedSq V (Z φ)) μ ∧
      (∫ φ, projectedSq V (Z φ) ∂μ) ≤ N.d * (pairCost p s C * (2*D*(20*r))) := by
  intro μ Z V
  have hs (i : Fin N.d) :
      Integrable (fun φ => (Z φ i)^2) μ ∧
      (∫ φ, (Z φ i)^2 ∂μ) ≤ pairCost p s C * (2*D*(20*r)) * V i := by
    unfold Z V factors gridVector
    rw [hf i]
    exact one_smear hS spin hc layer N ha hr i
  have hi (i : Fin N.d) (_ : i ∈ Finset.univ) := (hs i).1.div_const (V i)
  have hD := layer.nn
  have hM : 0 ≤ pairCost p s C :=
    add_nonneg hc.nn (mul_nonneg (sq_nonneg _) (zero_le_one.trans (R_one s)))
  have hR := N.pos
  unfold projectedSq
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _ : Fin N.d, pairCost p s C * (2*D*(20*r)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_div]
      have hv : 0 ≤ V i := variance_nonneg _ _ _ _
      rcases hv.eq_or_lt with he | hp
      · rw [← he, div_zero]; positivity
      exact (div_le_iff₀ hp).mpr (hs i).2
    _ = _ := by simp

def cost (S : Set Space) (c₀ τ D M : ℝ) :=
  (surfaceMeasure S).real univ * (64 * (M * (2 * D * (20 * τ)) + 1) / (c₀ * τ^2))

variable {τ k M : ℝ}

/-- The same constant pays for the clean projection and for all d
independent noise contributions, each of weighted variance 1/k. -/
theorem rank_bound (N : SurfaceNet S (τ/k) c₀) (hk : 0 < k) (ht : 0 < τ)
    (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    (N.d : ℝ) * (M * (2*D*(20*(τ/k)))) + N.d / k ≤ cost S c₀ τ D M * k := by
  let K := 64 * (M * (2 * D * (20 * τ)) + 1) / (c₀ * τ^2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right N.card_bound hK) hk.le)
  field_simp

theorem grid_clean (hS : IsCompact S) (spin : Inputs.SpinInequalities)
    (hc : PairControl p n s C) (layer : Surface.Layer (masses S s n) ρ c D)
    (N : SurfaceNet S (τ/k) c₀) (hk : 0 < k) (ht : 0 < τ) (hc₀ : 0 < c₀)
    (ha : mesh n ≤ 1) (hr : mesh n ≤ τ/k)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i) :
    (∫ φ, ∑ i, (gridVector hS s f j n φ i)^2 / gridVariance hS s (f (j i)) n
      ∂(periodic p n s).toMeasure) ≤ cost S c₀ τ D (pairCost p s C) * k := by
  have hM : 0 ≤ pairCost p s C :=
    add_nonneg hc.nn (mul_nonneg (sq_nonneg _) (zero_le_one.trans (R_one s)))
  exact (grid_moment hS spin hc layer N ha hr f j hf).2.trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ (N.d : ℝ)/k)).trans
      (rank_bound N hk ht hc₀ hM layer.nn))

end Clean

section Projection
variable {l d : ℕ} (m : Vec l) (b : Fin d → Vec l)

/-- Weighted sum of squares for each row. -/
def sizes (i : Fin d) := ∑ x, m x * (b i x)^2

def expand (t : Vec d) (x : Fin l) := ∑ i, t i * b i x

/-- Reconstruct from the weighted readings using the diagonal entries.
With positive weights, positive row norms and disjoint row supports,
this is the weighted orthogonal projection onto the row span. -/
def project (y : Vec l) := expand b (fun i => Posterior.project m b y i / sizes m b i)

theorem project_measurable : Measurable (project m b) := by
  unfold project expand Posterior.project
  fun_prop

theorem expand_sq (hd : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0) (t : Vec d) :
    square m (expand b t) = ∑ i, (t i)^2 * sizes m b i := by
  have he (x : Fin l) : expand b t x ^ 2 = ∑ i, (t i * b i x)^2 := by
    simpa only [Posterior.frequency, one_mul, expand] using
      Posterior.frequency_sq (fun _ => 1) b hd t x
  simp only [square, he, sizes, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem project_sq (hd : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0) (y : Vec l) :
    square m (project m b y) = projectedSq (sizes m b) (Posterior.project m b y) := by
  rw [project, expand_sq m b hd, projectedSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : sizes m b i = 0
  · simp [hi]
  field_simp

theorem row_expand (hd : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0) (t : Vec d) (i : Fin d) :
    Posterior.project m b (expand b t) i = t i * sizes m b i := by
  rw [Posterior.project, sizes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expand, Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · ring
  intro j _ hji
  rcases mul_eq_zero.mp (hd i j hji.symm x) with h | h <;> simp [h]

/-- The residual is orthogonal to every linear combination of the rows. -/
theorem project_orthogonal (hd : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0)
    (hp : ∀ i, 0 < sizes m b i) (y : Vec l) (t : Vec d) :
    (∑ x, m x * expand b t x * (y x - project m b y x)) = 0 := by
  have he (i) : Posterior.project m b (project m b y) i = Posterior.project m b y i := by
    rw [project, row_expand m b hd, div_mul_cancel₀ _ (hp i).ne']
  simp only [expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = t i * (Posterior.project m b y i - Posterior.project m b (project m b y) i) := by
      rw [Posterior.project, Posterior.project, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [he i, sub_self, mul_zero]

end Projection

section GridRows
open PinGradient NoisyResponse
variable {l d : ℕ}
variable (σ : Fin l ≃ Fixed (masses S s n))

def siteMass (x : Fin l) := masses S s n (σ x).val

def bumpRows (hS : IsCompact S) (f : ℕ → Test) (j : Fin d → ℕ) (i : Fin d) (x : Fin l) :=
  f (j i) (GridSurface.projection n s hS (σ x).val)

theorem siteMass_pos (x : Fin l) : 0 < siteMass σ x :=
  lt_of_le_of_ne (masses_nonneg _ _ _ _) (σ x).property.symm

theorem bumpRows_disjoint (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i)
    (i t : Fin N.d) (hit : i ≠ t) (x : Fin l) :
    bumpRows σ hS f j i x * bumpRows σ hS f j t x = 0 := by
  rw [bumpRows, bumpRows, hf, hf]
  exact N.mul_eq_zero hit _

theorem sizes_eq (hS : IsCompact S) (f : ℕ → Test) (j : Fin d → ℕ) :
    sizes (siteMass σ) (bumpRows σ hS f j) = factors hS s f j n := by
  ext i
  rw [factors, gridVariance, sum_onPins (masses S s n) _ (fun x hx => by simp [hx]),
    ← Equiv.sum_comp σ]
  rfl

theorem rows_eq (hS : IsCompact S) (f : ℕ → Test) (j : Fin d → ℕ) (φ : Torus n s → ℝ) :
    Posterior.project (siteMass σ) (bumpRows σ hS f j) (readPins σ φ) =
      gridVector hS s f j n φ := by
  ext i
  rw [gridVector, Infrared.smear, sum_onPins (masses S s n) _
    (fun x hx => by simp [smears, hx]), ← Equiv.sum_comp σ]
  rfl

theorem clean_projection (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i)
    (φ : Torus n s → ℝ) :
    square (siteMass σ) (project (siteMass σ) (bumpRows σ hS f j) (readPins σ φ)) =
      projectedSq (factors hS s f j n) (gridVector hS s f j n φ) := by
  rw [project_sq _ _ (bumpRows_disjoint σ hS N f j hf), sizes_eq, rows_eq]

end GridRows

section Noise
variable {l d : ℕ} {V z : Vec d} {w : Weight d} {k : ℝ}

theorem gaussian_second (z : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => x^2) (gaussianReal z v) ∧
    (∫ x : ℝ, x^2 ∂gaussianReal z v) = z^2 + v := by
  have h : MemLp id 2 (gaussianReal z v) := by simpa using
    (memLp_id_gaussianReal (μ := z) (v := v) 2)
  have he := variance_eq_sub h
  rw [variance_id_gaussianReal] at he
  change (v : ℝ) = (∫ x : ℝ, x^2 ∂gaussianReal z v) - (∫ x : ℝ, x ∂gaussianReal z v)^2 at he
  rw [integral_id_gaussianReal] at he
  exact ⟨h.integrable_sq, by linarith only [he]⟩

/-- The input can be the full site-noise vector or the smaller coordinate
noise vector. Only the law after taking the bump inner products matters. -/
theorem noisy_coordinate {u : Vec l → Vec d} (hu : Measurable u)
    (he : (standard l).map u = (standard d).map (noisy w z)) (i : Fin d) :
    Integrable (fun x => (u x i)^2) (standard l) ∧
    (∫ x, (u x i)^2 ∂standard l) = (z i)^2 + (w.val i)⁻¹ := by
  let g := fun x => u x i
  have hp : MeasurePreserving g (standard l) (gaussianReal (z i) (Posterior.variance w i)) := by
    refine ⟨(measurable_pi_apply i).comp hu, ?_⟩
    change (standard l).map ((Function.eval i) ∘ u) = _
    rw [← Measure.map_map (measurable_pi_apply i) hu, he, Posterior.noise_map_pi]
    exact (measurePreserving_eval (fun j => gaussianReal (z j) (Posterior.variance w j)) i).map_eq
  obtain ⟨hi,h⟩ := gaussian_second (z i) (Posterior.variance w i)
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  exact (integral_map (μ := standard l) hp.measurable.aemeasurable
    hm.aestronglyMeasurable).symm.trans (by rw [hp.map_eq]; exact h)

/-- For fixed clean data the weighted second moment increases by exactly
the number of observed directions divided by the precision scale. -/
theorem noise_moment {u : Vec l → Vec d} (hu : Measurable u)
    (he : (standard l).map u = (standard d).map (noisy w z))
    (hv : ∀ i, 0 < V i) (hw : ∀ i, w.val i = k / V i) :
    Integrable (fun x => projectedSq V (u x)) (standard l) ∧
    (∫ x, projectedSq V (u x) ∂standard l) = projectedSq V z + d/k := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := (noisy_coordinate hu he i).1.div_const (V i)
  unfold projectedSq
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have hd : (d : ℝ)/k = ∑ _ : Fin d, 1/k := by simp [div_eq_mul_inv]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, (noisy_coordinate hu he i).2, hw i, inv_div, add_div]
  have hvi := (hv i).ne'
  rw [div_right_comm (V i) k, div_self hvi]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem add_noise {U : Ω × Vec l → Vec d} {Z : Ω → Vec d}
    (hU : Measurable U) (hZ : Integrable (fun x => projectedSq V (Z x)) μ)
    (he : ∀ x, (standard l).map (fun u => U (x,u)) = (standard d).map (noisy w (Z x)))
    (hv : ∀ i, 0 < V i) (hw : ∀ i, w.val i = k / V i) :
    Integrable (fun x => projectedSq V (U x)) (μ.prod (standard l)) ∧
    (∫ x, projectedSq V (U x) ∂μ.prod (standard l)) =
      (∫ x, projectedSq V (Z x) ∂μ) + d/k := by
  let F := fun x => projectedSq V (U x)
  have hf (x) : 0 ≤ F x :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hv i).le
  have ht (x) := noise_moment (u := fun u => U (x,u))
    (hU.comp (measurable_const.prodMk measurable_id)) (he x) hv hw
  have h1 (x) : (∫ u, F (x,u) ∂standard l) = projectedSq V (Z x) + d/k := (ht x).2
  have hi : Integrable F (μ.prod (standard l)) := by
    refine (integrable_prod_iff ((projectedSq_measurable V).comp hU).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (ht x).1, ?_⟩
    change Integrable (fun x => ∫ u, ‖F (x,u)‖ ∂standard l) μ
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hf _), h1]
    exact hZ.add (integrable_const _)
  refine ⟨hi,(integral_prod _ hi).trans ?_⟩
  simp_rw [h1]
  rw [integral_add hZ (integrable_const _), integral_const, probReal_univ, one_smul]

end Noise

section Actual
open PinGradient NoisyResponse
variable {l d : ℕ} {k τ : ℝ}

/-- Weighted sum of squares after reconstruction of the noisy vector.
In noisy_eq the rows are disjoint with positive norms and the product
law supplies independent standard normals on the nonzero-mass pins. -/
def noisySq (hS : IsCompact S) (f : ℕ → Test) (j : Fin d → ℕ)
    (σ : Fin l ≃ Fixed (masses S s n)) (hk : 0 < k)
    (a : (Torus n s → ℝ) × Vec l) : ℝ :=
  square (siteMass σ)
    (project (siteMass σ) (bumpRows σ hS f j)
      (noisy (pinWeight σ hk (masses_nonneg S s n)) (readPins σ a.1) a.2))

/-- Orthogonality of disjoint bump rows makes their projected noise
independent. This gives the exact excess over the clean second moment. -/
theorem noisy_eq (hS : IsCompact S) (p : Parameters)
    (N : SurfaceNet S r c₀) (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i)
    (σ : Fin l ≃ Fixed (masses S s n)) (hk : 0 < k)
    (hv : ∀ i, 0 < gridVariance hS s (f (j i)) n)
    (hi : Integrable (fun φ => projectedSq (factors hS s f j n) (gridVector hS s f j n φ))
      (periodic p n s).toMeasure) :
    let μ := (periodic p n s).toMeasure
    Integrable (noisySq hS f j σ hk) (μ.prod (standard l)) ∧
    (∫ a, noisySq hS f j σ hk a ∂μ.prod (standard l)) =
      (∫ φ, projectedSq (factors hS s f j n) (gridVector hS s f j n φ) ∂μ) + N.d / k := by
  intro μ
  let w := pinWeight σ hk (masses_nonneg S s n)
  let w' := gridWeight hS s f j hk n
  let b := bumpRows σ hS f j
  let U := fun a => Posterior.project (siteMass σ) b (Posterior.observation w (readPins σ) a)
  have hU : Measurable U := (Posterior.project_measurable _ _).comp
    (Posterior.observation_meas w (readPins_continuous σ).measurable)
  have hd := bumpRows_disjoint σ hS N f j hf
  have hw (i) : w'.val i = k / factors hS s f j n i := ite_eq_left (hv i)
  have hw' (i) : w'.val i = k / (∑ x, siteMass σ x * b i x ^ 2) := by
    change w'.val i = k / sizes (siteMass σ) (bumpRows σ hS f j) i
    rw [sizes_eq, hw]
  have hmap (φ : Torus n s → ℝ) :
      (standard l).map (fun u => U (φ,u)) =
        (standard N.d).map (noisy w' (gridVector hS s f j n φ)) := by
    rw [← rows_eq σ hS f j φ]
    exact Posterior.project_noise (w := w) (siteMass_pos σ) hk hd (fun _ => rfl) hw' _
  have he : noisySq hS f j σ hk = fun a => projectedSq (factors hS s f j n) (U a) := by
    funext a
    rw [noisySq, project_sq _ _ hd, sizes_eq]
    rfl
  rw [he]
  exact add_noise hU hi hmap hv hw

/-- A single finite grid. Only the noise-identification step requires
the grid to meet all bumps. -/
theorem grid_noisy (hS : IsCompact S) (spin : Inputs.SpinInequalities)
    (hc : PairControl p n s C) (layer : Surface.Layer (masses S s n) ρ c D)
    (N : SurfaceNet S (τ/k) c₀) (hk : 0 < k) (ht : 0 < τ) (hc₀ : 0 < c₀)
    (ha : mesh n ≤ 1) (hr : mesh n ≤ τ/k)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hf : ∀ i, f (j i) = N.b i)
    (hv : ∀ i, 0 < gridVariance hS s (f (j i)) n)
    (σ : Fin l ≃ Fixed (masses S s n)) :
    let ν := (periodic p n s).toMeasure.prod (standard l)
    Integrable (noisySq hS f j σ hk) ν ∧
    (∫ a, noisySq hS f j σ hk a ∂ν) ≤ cost S c₀ τ D (pairCost p s C) * k := by
  have hM : 0 ≤ pairCost p s C :=
    add_nonneg hc.nn (mul_nonneg (sq_nonneg _) (zero_le_one.trans (R_one s)))
  obtain ⟨hi, hu⟩ := grid_moment hS spin hc layer N ha hr f j hf
  obtain ⟨hj, he⟩ := noisy_eq hS p N f j hf σ hk hv hi
  exact ⟨hj, he.trans_le ((add_le_add hu le_rfl).trans (rank_bound N hk ht hc₀ hM layer.nn))⟩

end Actual

section Uniform
open PinGradient
variable {U : Set Space} {τ k : ℝ}

/-- A single bound for the clean and noisy second moments.
The product law supplies independent noise on the enumerated pins
of nonzero mass. Disjoint rows give the projection interpretation. -/
def Control {d : ℕ} (hS : IsCompact S) (p : Parameters) (s : ℕ)
    (f : ℕ → Test) (j : Fin d → ℕ) (hk : 0 < k) (K : ℝ) (n : ℕ) : Prop :=
  let μ := (periodic p n s).toMeasure
  let V := factors hS s f j n
  let Z := gridVector hS s f j n
  (∀ i, 0 < V i) ∧
    Integrable (fun φ => projectedSq V (Z φ)) μ ∧
    (∫ φ, ∑ i, (Z φ i)^2 / V i ∂μ) ≤ K * k ∧
    ∀ (l : ℕ) (σ : Fin l ≃ Fixed (masses S s n)),
      Integrable (noisySq hS f j σ hk) (μ.prod (standard l)) ∧
      (∫ a, noisySq hS f j σ hk a ∂μ.prod (standard l)) ≤ K * k

/-- The bound holds with an arbitrary fixed positive scale factor τ,
for every net of radius τ/k, including when the frontier is empty.
The mesh threshold may depend on the net and k. -/
theorem uniform_of_pair (spin : Inputs.SpinInequalities)
    (hU : BoundedDomain U) (hs : frontier U ⊆ Metric.ball (0 : Space) ((side s : ℝ) / 8))
    (hc₀ : 0 < c₀) (ht : 0 < τ) (pair : ∀ᶠ n in atTop, PairControl p n s C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℝ) (hk : 0 < k) (N : SurfaceNet (frontier U) (τ/k) c₀)
      (f : ℕ → Test) (j : Fin N.d → ℕ), (∀ i, f (j i) = N.b i) →
      ∀ᶠ n in atTop, Control (frontier_compact hU) p s f j hk K n := by
  have room : frontier U ⊆ QuarticField.chart s :=
    hs.trans (Metric.ball_subset_ball (by linarith [(Nat.cast_nonneg (side s) : (0 : ℝ) ≤ _)]))
  obtain ⟨c, D, _, _, geom⟩ := GridLayer.layer_bounds hU
  let K := cost (frontier U) c₀ τ (9 * D) (pairCost p s C)
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk N f j hf
  have hp (i) : 0 < JointPredictor.variance (frontier U) (f (j i)) := by
    rw [hf i]
    exact lt_of_lt_of_le (by positivity) (N.integral_sq_lower i)
  filter_upwards [pair, geom s hs, gridWeight_eventually hU room f j hk hp,
    Cut.mesh_small.eventually (gt_mem_nhds (div_pos ht hk)),
    Cut.mesh_small.eventually (gt_mem_nhds zero_lt_one)] with n hpair hlayer hw hr ha
  have hL : Surface.Layer (masses (frontier U) s n) (GridLayer.rho n s (frontier U)) c (9*D) :=
    hlayer.1
  have hv (i) := (hw i).1
  have hu := mul_le_mul_of_nonneg_right (le_max_right 1 K) hk.le
  refine ⟨hv, (grid_moment (frontier_compact hU) spin hpair hL N ha.le hr.le f j hf).1,
    (grid_clean (frontier_compact hU) spin hpair hL N hk ht hc₀ ha.le hr.le f j hf).trans hu,
    fun l σ => ?_⟩
  obtain ⟨hi,hb⟩ := grid_noisy (frontier_compact hU) spin hpair hL N hk ht hc₀
    ha.le hr.le f j hf hv σ
  exact ⟨hi,hb.trans hu⟩

/-- S39 on the actual torus grids, using the established inputs to the
pair lemma. The field is arbitrary and the constant is independent of k. -/
theorem uniform (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (dom : Inputs.GaussianDomination p) (small : Inputs.SmallCubes p)
    (dir : Inputs.DirichletColumns) (bump : Inputs.ChartMoments p)
    (hU : BoundedDomain U) (hs : frontier U ⊆ Metric.ball (0 : Space) ((side s : ℝ) / 8))
    (hc₀ : 0 < c₀) (ht : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℝ) (hk : 0 < k) (N : SurfaceNet (frontier U) (τ/k) c₀)
      (f : ℕ → Test) (j : Fin N.d → ℕ), (∀ i, f (j i) = N.b i) →
      ∀ᶠ n in atTop, Control (frontier_compact hU) p s f j hk K n := by
  obtain ⟨_, _, hg⟩ := Infrared.pair_lemma pair add dom small dir bump s
  exact uniform_of_pair spin hU hs hc₀ ht hg

end Uniform

section Density
open PinGradient NoisyResponse
variable {l d : ℕ} {k : ℝ}

/-- The same noisy moment under the observation density used for the
fibre calculation. For disjoint rows with positive norms it measures
the squared length of the weighted orthogonal projection. -/
theorem density_moment (hS : IsCompact S) (p : Parameters)
    (f : ℕ → Test) (j : Fin d → ℕ) (σ : Fin l ≃ Fixed (masses S s n)) (hk : 0 < k) :
    let w := pinWeight σ hk (masses_nonneg S s n)
    let ν := volume.withDensity (fun y => ENNReal.ofReal
      (pinDensity σ w (interaction n adj) (fun _ => mesh n ^ 3 * p.field)
        (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) k y))
    (∫ y, square (siteMass σ) (project (siteMass σ) (bumpRows σ hS f j) y) ∂ν) =
      ∫ a, noisySq hS f j σ hk a ∂(periodic p n s).toMeasure.prod (standard l) := by
  intro w ν
  let Y := Posterior.observation w (readPins σ)
  have hY : Measurable Y := Posterior.observation_meas w (readPins_continuous σ).measurable
  have he : ((periodic p n s).toMeasure.prod (standard l)).map Y = ν := by
    rw [show (periodic p n s).toMeasure =
      Laplace.fieldLaw p n s (Laplace.constant n s p.field) from Laplace.periodic_eq p n s p.field]
    exact noisy_map σ w (interaction n adj) (fun _ => mesh n ^ 3 * p.field)
      (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
      (mul_pos p.positive (pow_pos (mesh_pos n) _)) (fun _ => rfl)
  have hsq : Measurable (square (siteMass σ)) := by unfold square; fun_prop
  rw [← he]
  exact integral_map hY.aemeasurable (hsq.comp (project_measurable _ _)).aestronglyMeasurable

end Density

end QuarticField.ProjectedMoment
end
