-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NormalProjection
public import QuarticField.WeightedCoordinates
public import QuarticField.ProjectedMoment

@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace
namespace QuarticField.Surface.ProjectedNoise
open Denoise NormalProjection

variable {l q : ℕ} {m : Vec l} {b : Fin q → Vec l} {k : ℝ}

/-- Divide the unnormalized patch readings by their weighted row norms. -/
def normalize (m : Vec l) (b : Fin q → Vec l) : Vec q →L[ℝ] E q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => z i / Real.sqrt (V m b i)
    map_add' := by
      intro z t
      ext i
      exact add_div (z i) (t i) _
    map_smul' := by
      intro a z
      ext i
      change (a * z i) / Real.sqrt (V m b i) = a * (z i / Real.sqrt (V m b i))
      rw [mul_div_assoc] }

theorem normalize_apply (m : Vec l) (b : Fin q → Vec l) (z : Vec q) (i : Fin q) :
    normalize m b z i = z i / Real.sqrt (V m b i) := rfl

theorem normalize_continuous (m : Vec l) (b : Fin q → Vec l) :
    Continuous (normalize m b) := (normalize m b).continuous

theorem V_eq (m : Vec l) (b : Fin q → Vec l) :
    V m b = ProjectedMoment.sizes m b := rfl

/-- Commutativity of the change of site coordinates and the patch reading. -/
theorem π_fromCoords (hm : ∀ j, 0 < m j) (b : Fin q → Vec l) (y : Vec l) :
    π m b (WeightedCoordinates.fromCoords m y) = normalize m b (Posterior.project m b y) := by
  ext i
  rw [← adjoint_ι, adjoint_apply, normalize_apply, Posterior.project]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change Real.sqrt (m j) * b i j * (y j * Real.sqrt (m j)) = _
  calc
    _ = (Real.sqrt (m j))^2 * b i j * y j := by ring
    _ = _ := by rw [Real.sq_sqrt (hm j).le]

/-- The Euclidean square is exactly the scalar moment used in the grid bounds. -/
theorem norm_normalize_sq (hv : ∀ i, 0 < V m b i) (z : Vec q) :
    ‖normalize m b z‖ ^ 2 = ProjectedMoment.projectedSq (V m b) z := by
  rw [← real_inner_self_eq_norm_sq, inner_coords, ProjectedMoment.projectedSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sq, normalize_apply, div_pow, Real.sq_sqrt (hv i).le]

theorem norm_project_sq (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i t, i ≠ t → ∀ j, b i j * b t j = 0) (y : Vec l) :
    ‖normalize m b (Posterior.project m b y)‖ ^ 2 =
      square m (ProjectedMoment.project m b y) := by
  rw [norm_normalize_sq hv, V_eq, ProjectedMoment.project_sq m b hd]

theorem norm_π_fromCoords_sq (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i t, i ≠ t → ∀ j, b i j * b t j = 0) (y : Vec l) :
    ‖π m b (WeightedCoordinates.fromCoords m y)‖ ^ 2 =
      square m (ProjectedMoment.project m b y) := by
  rw [π_fromCoords hm, norm_project_sq hv hd]

/-- The clean data and the independent additive contribution of a
standard noise sample in site coordinates. -/
def X (m : Vec l) (b : Fin q → Vec l) (y : Vec l) : E q :=
  normalize m b (Posterior.project m b y)

def noise (m : Vec l) (b : Fin q → Vec l) (w : Weight l) (u : Vec l) : E q :=
  X m b (noisy w 0 u)

theorem X_continuous (m : Vec l) (b : Fin q → Vec l) : Continuous (X m b) :=
  (normalize_continuous m b).comp (Posterior.project_continuous m b)

theorem noisy_continuous (w : Weight l) :
    Continuous (fun a : Vec l × Vec l => noisy w a.1 a.2) := by
  unfold noisy
  fun_prop

theorem noise_continuous (m : Vec l) (b : Fin q → Vec l) (w : Weight l) :
    Continuous (noise m b w) :=
  (X_continuous m b).comp ((noisy_continuous w).comp
    ((continuous_const (y := (0 : Vec l))).prodMk continuous_id))

theorem X_add (m : Vec l) (b : Fin q → Vec l) (x y : Vec l) :
    X m b (x + y) = X m b x + X m b y := by
  have h : Posterior.project m b (x+y) = Posterior.project m b x + Posterior.project m b y := by
    ext i
    simp only [Posterior.project,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  unfold X
  rw [h,map_add]

theorem X_noisy (m : Vec l) (b : Fin q → Vec l) (w : Weight l) (y u : Vec l) :
    X m b (noisy w y u) = X m b y + noise m b w u := by
  have eq : noisy w y u = y + noisy w 0 u := by
    ext j
    simp only [noisy,Pi.add_apply,Pi.zero_apply,zero_add]
  rw [eq,X_add]
  rfl

theorem π_noisy (hm : ∀ j, 0 < m j) (b : Fin q → Vec l) (w : Weight l) (y u : Vec l) :
    π m b (WeightedCoordinates.fromCoords m (noisy w y u)) = X m b y + noise m b w u := by
  rw [π_fromCoords hm]
  exact X_noisy m b w y u

/-- For site precision k times m, multiplication by the square root of
the mass leaves the same scalar noise scale at every site. -/
theorem noise_scale (hm : ∀ j, 0 < m j) (hk : 0 < k) (b : Fin q → Vec l)
    {w : Weight l} (hw : ∀ j, w.val j = k * m j) (u : Vec l) :
    noise m b w u = (Real.sqrt k)⁻¹ • π m b (WithLp.toLp 2 u) := by
  have eq : WeightedCoordinates.fromCoords m (noisy w 0 u) =
      (Real.sqrt k)⁻¹ • (WithLp.toLp 2 u : E l) := by
    ext j
    change (0 + u j / Real.sqrt (w.val j)) * Real.sqrt (m j) =
      (Real.sqrt k)⁻¹ * u j
    rw [zero_add,hw,Real.sqrt_mul hk.le]
    have hj := (Real.sqrt_pos.mpr (hm j)).ne'
    have h := (Real.sqrt_pos.mpr hk).ne'
    field_simp
  unfold noise X
  rw [← π_fromCoords hm,eq,map_smul]

/-- Normalized noisy patch data for an arbitrary clean site map. -/
theorem projected_noisy {Ω : Type*} (Y : Ω → Vec l)
    (hm : ∀ j, 0 < m j) (hk : 0 < k) (b : Fin q → Vec l) (φ : Ω) (u : Vec l) :
    π m b (WeightedCoordinates.fromCoords m (noisy (Posterior.sitePrecision k m hk hm) (Y φ) u)) =
      X m b (Y φ) + noise m b (Posterior.sitePrecision k m hk hm) u :=
  π_noisy hm b _ _ _

theorem clean_continuous {Ω : Type*} [TopologicalSpace Ω] {Y : Ω → Vec l}
    (m : Vec l) (b : Fin q → Vec l) (hY : Continuous Y) :
    Continuous (fun φ => X m b (Y φ)) := (X_continuous m b).comp hY

theorem projected_noisy_continuous {Ω : Type*} [TopologicalSpace Ω] {Y : Ω → Vec l}
    (hm : ∀ j, 0 < m j) (b : Fin q → Vec l) (w : Weight l) (hY : Continuous Y) :
    Continuous (fun a : Ω × Vec l =>
      π m b (WeightedCoordinates.fromCoords m (noisy w (Y a.1) a.2))) := by
  simp_rw [π_noisy hm]
  exact ((clean_continuous m b hY).comp continuous_fst).add
    ((noise_continuous m b w).comp continuous_snd)

/-- Quantitative comparison from the maximum norm to the normalized
Euclidean norm, valid also when there are no rows. -/
theorem normalize_bound {v : ℝ} (hv : 0 < v) (hV : ∀ i, v ≤ V m b i) (z : Vec q) :
    ‖normalize m b z‖ ≤ Real.sqrt ((q : ℝ) / v) * ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_normalize_sq (fun i => hv.trans_le (hV i)), mul_pow,
    Real.sq_sqrt (by positivity), ProjectedMoment.projectedSq]
  calc
    _ ≤ ∑ _ : Fin q, ‖z‖^2 / v := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : (z i)^2 ≤ ‖z‖^2 := by
        have hh := norm_le_pi_norm z i
        rw [Real.norm_eq_abs] at hh
        exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hh 2)
      exact (div_le_div_of_nonneg_right hi (hv.trans_le (hV i)).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hv (hV i))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem normalize_lipschitz {v : ℝ} (hv : 0 < v) (hV : ∀ i, v ≤ V m b i) :
    LipschitzWith (Real.sqrt ((q : ℝ) / v)).toNNReal (normalize m b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact normalize_bound hv hV _

end QuarticField.Surface.ProjectedNoise
end
