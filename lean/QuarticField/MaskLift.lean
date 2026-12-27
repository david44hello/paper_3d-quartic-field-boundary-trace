-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalReduction
public import QuarticField.NormalProjection
public import QuarticField.SurfaceNet
public import QuarticField.JointPredictor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.MaskLift
open Surface.NormalProjection GridSurface JointPredictor Denoise

variable {q : ℕ}

def masked (keep : Set (Fin q)) (b : Fin q → Test) (i : Fin q) : Test :=
  if i ∈ keep then b i else 0

def normalize (v : Vec q) (x : Vec q) : E q :=
  WithLp.toLp 2 (fun i => x i / Real.sqrt (v i))

theorem normalize_apply (v x : Vec q) (i : Fin q) :
    normalize v x i = x i / Real.sqrt (v i) := rfl

def lift (v : Vec q) (g : E q → ℝ) (x : Vec q) := g (normalize v x)

theorem lift_bound (v : Vec q) {g : E q → ℝ} (hg : ∀ z, |g z| ≤ 1) (x : Vec q) :
    |lift v g x| ≤ 1 := hg _

variable {keep : Set (Fin q)} {g : E q → ℝ} {v : Vec q} {δ L : ℝ}

/-- A Lipschitz estimate through P implies exact independence of all
discarded coordinates, including when the retained set is empty. -/
theorem agree (hl : ∀ x y, |g x - g y| ≤ L * ‖P keep (x-y)‖)
    {x y : E q} (he : ∀ i ∈ keep, x i = y i) : g x = g y := by
  have hz : P keep (x-y) = 0 := by
    ext i
    rw [P_apply]
    by_cases hi : i ∈ keep
    · simp [hi, he i hi]
    simp [hi]
  have h := hl x y
  rw [hz, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- An ordinary maximum-norm perturbation changes the retained normalized
vector by at most sqrt(q / δ) times its size. -/
theorem norm_bound (hδ : 0 < δ) (hv : ∀ i ∈ keep, δ ≤ v i) (x y : Vec q) :
    ‖P keep (normalize v x - normalize v y)‖ ≤ Real.sqrt (q / δ) * dist x y := by
  let z := P keep (normalize v x - normalize v y)
  have hcoord (i : Fin q) : (z i)^2 ≤ (dist x y)^2 / δ := by
    unfold z
    rw [P_apply]
    by_cases hi : i ∈ keep
    · have hpos := hδ.trans_le (hv i hi)
      have hxy := dist_le_pi_dist x y i
      rw [Real.dist_eq] at hxy
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hxy 2
      rw [sq_abs] at h2
      rw [ite_eq_left hi, PiLp.sub_apply, normalize_apply, normalize_apply,
        ← sub_div, div_pow, Real.sq_sqrt hpos.le]
      exact (div_le_div_of_nonneg_right h2 hpos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hδ (hv i hi))
    rw [ite_eq_right hi, sq, zero_mul]
    positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, inner_coords, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin q, (dist x y)^2 / δ :=
      Finset.sum_le_sum fun i _ => (sq (z i)).symm.trans_le (hcoord i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

def lipCost (q : ℕ) (L δ : ℝ) := max L 0 * Real.sqrt (q / δ)

theorem lift_lip (hδ : 0 < δ) (hv : ∀ i ∈ keep, δ ≤ v i)
    (hl : ∀ x y, |g x - g y| ≤ L * ‖P keep (x-y)‖) (x y : Vec q) :
    dist (lift v g x) (lift v g y) ≤ lipCost q L δ * dist x y := by
  rw [Real.dist_eq, lipCost, mul_assoc]
  exact (hl _ _).trans (mul_le_mul (le_max_left _ _) (norm_bound hδ hv x y)
    (norm_nonneg _) (le_max_right _ _))

section Grid
variable {S : Set Space} {s n : ℕ} {b : Fin q → Test}

def raw (hS : IsCompact S) (s n : ℕ) (b : Fin q → Test) (φ : Torus n s → ℝ) : Vec q :=
  fun i => Infrared.smear (smears hS s (b i) n) φ

def variances (hS : IsCompact S) (s n : ℕ) (b : Fin q → Test) : Vec q :=
  fun i => gridVariance hS s (b i) n

theorem masked_apply (keep : Set (Fin q)) (b : Fin q → Test) (i : Fin q) (hi : i ∈ keep) :
    masked keep b i = b i := ite_eq_left hi

theorem masked_support {W : Set Space} (hs : ∀ i ∈ keep, tsupport (b i) ⊆ W) (i : Fin q) :
    tsupport (masked keep b i) ⊆ W := by
  by_cases hi : i ∈ keep
  · rw [masked_apply keep b i hi]; exact hs i hi
  rw [masked, ite_eq_right hi]
  change tsupport (0 : Space → ℝ) ⊆ W
  rw [tsupport_zero]
  exact empty_subset _

theorem raw_masked (hS : IsCompact S) (b : Fin q → Test) (keep : Set (Fin q))
    (φ : Torus n s → ℝ) (i : Fin q) :
    raw hS s n (masked keep b) φ i = if i ∈ keep then raw hS s n b φ i else 0 := by
  by_cases hi : i ∈ keep
  · rw [raw, masked_apply keep b i hi, ite_eq_left hi]; rfl
  rw [raw, masked, ite_eq_right hi, ite_eq_right hi]
  change Infrared.smear (fun x => masses S s n x * (0 : ℝ)) φ = 0
  simp [Infrared.smear]

/-- Exact factorization of the full-grid predictor, pointwise on all
configurations. The raw list uses the same indices and zero discarded tests. -/
theorem lift_eq (hS : IsCompact S) (b : Fin q → Test)
    (hl : ∀ x y, |g x - g y| ≤ L * ‖P keep (x-y)‖) (v : Vec q) (φ : Torus n s → ℝ) :
    g (normalize v (raw hS s n b φ)) = lift v g (raw hS s n (masked keep b) φ) := by
  apply agree hl
  intro i hi
  rw [normalize_apply, normalize_apply, raw_masked, ite_eq_left hi]

end Grid

section Reduction
open PinGradient
variable {p : Parameters} {Ω : Domain} {s R M n : ℕ} {b : Fin q → Test}

/-- Input from the normalized projection argument at one mesh. Only the
observed predictor may vary with G, while the list, mask, scales and
Lipschitz bound stay fixed. -/
def NormalizedBound (p : Parameters) (Ω : Domain) (s R M n : ℕ)
    (b : Fin q → Test) (keep : Set (Fin q)) (v : Vec q) (L : ℝ) : Prop :=
  let m := masses (frontier Ω.val) s n
  ∀ G : (Fixed m → ℝ) → ℝ, (∀ y, |G y| ≤ 1) →
    CoordLip G (FixedPinsResponse.pinCost (cube n R) m M) →
    ∃ g : E q → ℝ, (∀ z, |g z| ≤ 1) ∧
      (∀ x y, |g x - g y| ≤ L * ‖P keep (x-y)‖) ∧
      (∫ φ, (G (fun i => φ i.val) -
        g (normalize v (raw (frontier_compact Ω.property) s n b φ)))^2
        ∂(periodic p n s).toMeasure) ≤ 1/((M:ℝ)+1)

/-- Deterministic change of coordinates into the ordinary list estimate.
No lower bound is used for a discarded row. -/
theorem finiteBound (hδ : 0 < δ) (hv : ∀ i ∈ keep, δ ≤ v i)
    (h : NormalizedBound p Ω s R M n b keep v L) :
    GridPatch.FiniteBound p Ω s R M n (masked keep b) (lipCost q L δ) := by
  intro G hG hLip
  obtain ⟨g,hg,hl,he⟩ := h G hG hLip
  refine ⟨lift v g, lift_bound v hg, lift_lip hδ hv hl, ?_⟩
  simp_rw [lift_eq (frontier_compact Ω.property) b hl v] at he
  exact he

variable {r c₀ : ℝ}

/-- The discrete norm of every sampled bump is bounded below, using
the squared bump as the continuous test in the area limit. -/
theorem variance_lower (hs : frontier Ω.val ⊆ QuarticField.chart s)
    (N : SurfaceNet (frontier Ω.val) r c₀) (hc : 0 < c₀) :
    ∀ᶠ n in atTop, ∀ i,
      c₀*r^2/128 ≤ variances (frontier_compact Ω.property) s n N.b i := by
  refine eventually_all.mpr fun i => ?_
  have hr := N.pos
  have hlow : c₀*r^2/128 < JointPredictor.variance (frontier Ω.val) (N.b i) :=
    lt_of_lt_of_le (by linarith only [mul_pos hc (sq_pos_of_pos hr)]) (N.integral_sq_lower i)
  exact ((variance_tendsto Ω.property hs (N.b i)).eventually (lt_mem_nhds hlow)).mono
    fun _ hn => hn.le

/-- A mesh-independent constant for the masked net, with k and the
radius held fixed while the mesh is refined. -/
theorem net_finiteBound (hs : frontier Ω.val ⊆ QuarticField.chart s)
    (N : SurfaceNet (frontier Ω.val) r c₀) (hc : 0 < c₀) {keep : Set (Fin N.d)}
    (h : ∀ᶠ n in atTop, NormalizedBound p Ω s R M n N.b keep
      (variances (frontier_compact Ω.property) s n N.b) L) :
    ∀ᶠ n in atTop, GridPatch.FiniteBound p Ω s R M n (masked keep N.b)
      (lipCost N.d L (c₀*r^2/128)) := by
  have hr := N.pos
  filter_upwards [variance_lower hs N hc, h] with n hn hbound
  exact finiteBound (by positivity) (fun i _ => hn i) hbound

theorem net_admits (hs : frontier Ω.val ⊆ QuarticField.chart s)
    (N : SurfaceNet (frontier Ω.val) r c₀) (hc : 0 < c₀) {keep : Set (Fin N.d)}
    (supp : ∀ i ∈ keep, tsupport (N.b i) ⊆ Metric.ball 0 ((R:ℝ)+6))
    (h : ∀ᶠ n in atTop, NormalizedBound p Ω s R M n N.b keep
      (variances (frontier_compact Ω.property) s n N.b) L) :
    GridPatch.Admits p Ω s R M (masked keep N.b) :=
  GridPatch.admits (masked_support supp) (net_finiteBound hs N hc h)

end Reduction

section Projection
open PinGradient
variable {l n s : ℕ} {S : Set Space}

/-- Weighted site coordinates for the Euclidean version of the pin space. -/
def weighted (m y : Vec l) : E l :=
  WithLp.toLp 2 (fun j => Real.sqrt (m j) * y j)

theorem project_eq {m : Vec l} (hm : ∀ j, 0 ≤ m j) (b : Fin q → Vec l) (y : Vec l) :
    Surface.NormalProjection.π m b (weighted m y) =
      normalize (V m b) (fun i => ∑ j, m j * b i j * y j) := by
  ext i
  rw [← adjoint_ι, adjoint_apply, normalize_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change Real.sqrt (m j) * b i j * (Real.sqrt (m j) * y j) = _
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hm j), mul_assoc]

variable (σ : Fin l ≃ Fixed (masses S s n))

def siteMass (j : Fin l) := masses S s n (σ j).val

def rows (hS : IsCompact S) (b : Fin q → Test) (i : Fin q) (j : Fin l) :=
  b i (projection n s hS (σ j).val)

theorem V_eq (hS : IsCompact S) (b : Fin q → Test) :
    V (siteMass σ) (rows σ hS b) = variances hS s n b := by
  funext i
  rw [variances, gridVariance, NoisyResponse.sum_onPins (masses S s n) _ (fun j hj => by simp [hj]),
    ← Equiv.sum_comp σ]
  rfl

/-- The normalized full observation is exactly the orthonormal row
projection used by the fibre estimate. -/
theorem grid_project (hS : IsCompact S) (b : Fin q → Test) (φ : Torus n s → ℝ) :
    Surface.NormalProjection.π (siteMass σ) (rows σ hS b)
      (weighted (siteMass σ) (fun j => φ (σ j).val)) =
    normalize (variances hS s n b) (raw hS s n b φ) := by
  have hm (j) : 0 ≤ siteMass σ j := masses_nonneg _ _ _ _
  rw [project_eq hm, V_eq]
  apply congrArg (normalize (variances hS s n b))
  funext i
  rw [raw, Infrared.smear, NoisyResponse.sum_onPins (masses S s n) _
    (fun j hj => by simp [smears, hj]), ← Equiv.sum_comp σ]
  rfl

end Projection

end QuarticField.MaskLift
end
