-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ProjectedNoise

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Surface.MeshNoise
open GridSurface JointPredictor QuarticField.Geometry Denoise PinGradient NoisyResponse
open NormalProjection ProjectedMoment

variable {q l n s : ℕ} {S : Set Space} {r c₀ k C : ℝ} {p : Parameters}

/-- Unnormalized mesh readings and their variance factors in the order of a
finite list of tests. These definitions do not depend on an enumeration of pins. -/
def raw (hS : IsCompact S) (s n : ℕ) (b : Fin q → Test) (φ : Torus n s → ℝ) : Vec q :=
  fun i => Infrared.smear (smears hS s (b i) n) φ

def variances (hS : IsCompact S) (s n : ℕ) (b : Fin q → Test) : Vec q :=
  fun i => gridVariance hS s (b i) n

def normalize (v z : Vec q) : E q := WithLp.toLp 2 fun i => z i / Real.sqrt (v i)

/-- Undo the Euclidean normalization by multiplying by the square root
of each variance factor. -/
def decode (v : Vec q) : E q →L[ℝ] Vec q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z i => z i * Real.sqrt (v i)
    map_add' := by
      intro z t
      funext i
      exact add_mul (z i) (t i) _
    map_smul' := by
      intro a z
      funext i
      change a * z i * Real.sqrt (v i) = a * (z i * Real.sqrt (v i))
      exact mul_assoc _ _ _ }

theorem decode_apply (v : Vec q) (z : E q) (i : Fin q) :
    decode v z i = z i * Real.sqrt (v i) := rfl

theorem decode_normalize {v : Vec q} (hv : ∀ i, 0 < v i) (z : Vec q) :
    decode v (normalize v z) = z := by
  funext i
  exact div_mul_cancel₀ (z i) (Real.sqrt_pos.mpr (hv i)).ne'

theorem normalize_decode {v : Vec q} (hv : ∀ i, 0 < v i) (z : E q) :
    normalize v (decode v z) = z := by
  ext i
  exact mul_div_cancel_right₀ (z i) (Real.sqrt_pos.mpr (hv i)).ne'

variable (σ : Fin l ≃ Fixed (masses S s n)) (hS : IsCompact S)

/-- Clean normalized data, using the actual spin coordinates. -/
def clean (f : ℕ → Test) (j : Fin q → ℕ) (φ : Torus n s → ℝ) : E q :=
  ProjectedNoise.X (siteMass σ) (bumpRows σ hS f j) (readPins σ φ)

/-- Independent standard site noises projected in the same coordinates. -/
def noise (f : ℕ → Test) (j : Fin q → ℕ) (hk : 0 < k) : Vec l → E q :=
  ProjectedNoise.noise (siteMass σ) (bumpRows σ hS f j)
    (pinWeight σ hk (masses_nonneg S s n))

theorem clean_continuous (f : ℕ → Test) (j : Fin q → ℕ) :
    Continuous (clean σ hS f j) :=
  ProjectedNoise.clean_continuous _ _ (readPins_continuous σ)

theorem noise_continuous (f : ℕ → Test) (j : Fin q → ℕ) (hk : 0 < k) :
    Continuous (noise σ hS f j hk) := ProjectedNoise.noise_continuous _ _ _

theorem clean_grid (f : ℕ → Test) (j : Fin q → ℕ) (φ : Torus n s → ℝ) :
    clean σ hS f j φ = normalize (factors hS s f j n) (gridVector hS s f j n φ) := by
  unfold clean ProjectedNoise.X
  rw [rows_eq σ hS f j φ, ← sizes_eq σ hS f j]
  rfl

theorem noisy_grid (f : ℕ → Test) (j : Fin q → ℕ) (hk : 0 < k)
    (a : (Torus n s → ℝ) × Vec l) :
    LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk) a =
      ProjectedNoise.X (siteMass σ) (bumpRows σ hS f j)
        (noisy (pinWeight σ hk (masses_nonneg S s n)) (readPins σ a.1) a.2) :=
  (ProjectedNoise.X_noisy _ _ _ _ _).symm

variable (N : SurfaceNet S r c₀) (f : ℕ → Test) (j : Fin N.d → ℕ)
  (hf : ∀ i, f (j i) = N.b i)

include hf in
theorem raw_eq (φ : Torus n s → ℝ) :
    gridVector hS s f j n φ = raw hS s n N.b φ := by
  funext i
  rw [gridVector,raw,hf]

include hf in
theorem variances_eq (s n : ℕ) :
    factors hS s f j n = variances hS s n N.b := by
  funext i
  rw [factors,variances,hf]

include hf in
theorem clean_eq (φ : Torus n s → ℝ) :
    clean σ hS f j φ = normalize (variances hS s n N.b) (raw hS s n N.b φ) := by
  rw [clean_grid, raw_eq hS N f j hf, variances_eq hS N f j hf]

variable {hk : 0 < k}

theorem V_positive (hc : Control hS p s f j hk C n) :
    ∀ i, 0 < V (siteMass σ) (bumpRows σ hS f j) i := by
  rw [ProjectedNoise.V_eq, sizes_eq]
  exact hc.1

include hf in
theorem noisy_sq (hc : Control hS p s f j hk C n)
    (a : (Torus n s → ℝ) × Vec l) :
    ‖LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk) a‖ ^ 2 =
      noisySq hS f j σ hk a := by
  rw [noisy_grid]
  exact ProjectedNoise.norm_project_sq (V_positive σ hS N f j hc)
    (bumpRows_disjoint σ hS N f j hf) _

include hf in
/-- Exactly the two moment hypotheses in Estimates.average_rate. -/
theorem moment (hc : Control hS p s f j hk C n) :
    let μ := (periodic p n s).toMeasure.prod (standard l)
    let Y := LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk)
    Integrable (fun a => ‖Y a‖ ^ 2) μ ∧ (∫ a, ‖Y a‖ ^ 2 ∂μ) ≤ C * k := by
  dsimp only
  simp_rw [noisy_sq σ hS N f j hf hc]
  exact hc.2.2.2 l σ

include hf in
theorem variances_pos (hc : Control hS p s f j hk C n) :
    ∀ i, 0 < variances hS s n N.b i := by
  rw [← variances_eq hS N f j hf]
  exact hc.1

include hf in
theorem decode_clean (hc : Control hS p s f j hk C n) (φ : Torus n s → ℝ) :
    decode (variances hS s n N.b) (clean σ hS f j φ) = raw hS s n N.b φ := by
  rw [clean_eq σ hS N f j hf, decode_normalize (variances_pos hS N f j hf hc)]

include hf in
/-- The same decoder works for every site vector, including noisy observations. -/
theorem decode_project (hc : Control hS p s f j hk C n) (y : Vec l) :
    decode (variances hS s n N.b)
      (ProjectedNoise.X (siteMass σ) (bumpRows σ hS f j) y) =
      Posterior.project (siteMass σ) (bumpRows σ hS f j) y := by
  rw [← variances_eq hS N f j hf, ← sizes_eq σ hS f j, ← ProjectedNoise.V_eq]
  exact decode_normalize (V_positive σ hS N f j hc) _

include hf in
theorem decode_noisy (hc : Control hS p s f j hk C n)
    (a : (Torus n s → ℝ) × Vec l) :
    decode (variances hS s n N.b)
      (LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk) a) =
      Posterior.project (siteMass σ) (bumpRows σ hS f j)
        (noisy (pinWeight σ hk (masses_nonneg S s n)) (readPins σ a.1) a.2) := by
  rw [noisy_grid, decode_project σ hS N f j hf hc]

include hf in
/-- Average the retained predictor on the actual grid. The only risk
input is for the original unmasked noisy observations. -/
theorem average_rate (hc : Control hS p s f j hk C n)
    {embed : E N.d → E l} {W : E l →L[ℝ] E l} {P : E N.d →L[ℝ] E N.d}
    {g : E N.d → ℝ} {F A D B : ℝ}
    (est : LocalizePredictor.Estimates embed W g k F A D)
    (ret : LocalizePredictor.Retains embed W P)
    {G : (Torus n s → ℝ) → ℝ} (hG : AEStronglyMeasurable G (periodic p n s).toMeasure)
    (hold : Integrable (fun a => (G a.1 -
      g (LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk) a))^2)
        ((periodic p n s).toMeasure.prod (standard l)))
    (hk₁ : 1 ≤ k) (hB : 0 ≤ B)
    (hrisk : (∫ a, (G a.1 -
      g (LocalizePredictor.noisy (clean σ hS f j) (noise σ hS f j hk) a))^2
        ∂(periodic p n s).toMeasure.prod (standard l)) ≤ B/k) :
    let ψ := LocalizePredictor.averaged (standard l) (noise σ hS f j hk) P g
    let Y := fun φ => normalize (variances hS s n N.b) (raw hS s n N.b φ)
    Integrable (fun φ => (G φ - ψ (Y φ))^2) (periodic p n s).toMeasure ∧
    (∫ φ, (G φ - ψ (Y φ))^2 ∂(periodic p n s).toMeasure) ≤
      (2*B + 2*D^2*C) * k ^ (-(1/3 : ℝ)) := by
  obtain ⟨hi,hm⟩ := moment σ hS N f j hf hc
  have h := est.average_rate ret (noise_continuous σ hS f j hk).aestronglyMeasurable
    (clean_continuous σ hS f j).aestronglyMeasurable hG hi hm hold hk₁ hB hrisk
  simp_rw [clean_eq σ hS N f j hf] at h
  exact h

end QuarticField.Surface.MeshNoise
end
