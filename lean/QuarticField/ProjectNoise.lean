-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Posterior

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology ENNReal NNReal
namespace QuarticField.Posterior
open Denoise

variable {d r : ℕ}

theorem project_continuous (m : Vec r) (b : Fin d → Vec r) : Continuous (project m b) := by
  unfold project
  fun_prop

theorem project_measurable (m : Vec r) (b : Fin d → Vec r) : Measurable (project m b) :=
  (project_continuous m b).measurable

/-- Pull back a frequency on the patches to the full site vector. -/
def frequency (m : Vec r) (b : Fin d → Vec r) (t : Vec d) : Vec r :=
  fun j => ∑ i, t i * (m j * b i j)

theorem frequency_apply (m : Vec r) (b : Fin d → Vec r) (t : Vec d) (x : Vec r) :
    (∑ i, t i * project m b x i) = ∑ j, frequency m b t j * x j := by
  simp only [project, frequency, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- At each site only one patch can contribute to the squared frequency. -/
theorem frequency_sq (m : Vec r) (b : Fin d → Vec r)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0) (t : Vec d) (j : Fin r) :
    frequency m b t j ^ 2 = ∑ i, (t i * (m j * b i j)) ^ 2 := by
  rw [frequency, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi, sq]
  intro l _ hli
  rcases mul_eq_zero.mp (hd i l hli.symm j) with h|h <;> simp [h]

variable {m : Vec r} {b : Fin d → Vec r} {k : ℝ} {w : Weight r} {w' : Weight d}

/-- Equality of the variance forms for the original and projected Gaussians. -/
theorem frequency_variance (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2)) (t : Vec d) :
    (∑ j, (variance w j : ℝ) * (frequency m b t j)^2) =
      ∑ i, (variance w' i : ℝ) * (t i)^2 := by
  change (∑ j, (w.val j)⁻¹ * (frequency m b t j)^2) =
    ∑ i, (w'.val i)⁻¹ * (t i)^2
  simp only [hw, hw', frequency_sq m b hd t, inv_div, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hj := hm j
  field_simp

/-- The Fourier test at a given finite vector of real frequencies. -/
def wave (t x : Vec d) : ℂ :=
  Complex.exp ((↑(∑ i, t i * x i) : ℂ) * Complex.I)

theorem wave_continuous (t : Vec d) : Continuous (wave t) := by
  unfold wave
  fun_prop

theorem gaussian_wave (z t : Vec d) (v : Fin d → ℝ≥0) :
    (∫ x, wave t x ∂Measure.pi (fun i => gaussianReal (z i) (v i))) =
      Complex.exp ((↑(∑ i, t i * z i) : ℂ) * Complex.I -
        (↑(∑ i, (v i : ℝ) * (t i)^2) : ℂ) / 2) := by
  let g := fun i (x : ℝ) => Complex.exp ((t i : ℂ) * (x : ℂ) * Complex.I)
  have he (x : Vec d) : wave t x = ∏ i, g i (x i) := by
    simp only [wave, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, Complex.exp_sum, g]
  have hg (i) : (∫ x, g i x ∂gaussianReal (z i) (v i)) =
      charFun (gaussianReal (z i) (v i)) (t i) := (charFun_apply_real _).symm
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod g]
  simp only [hg, charFun_gaussianReal, ← Complex.exp_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- The coordinate Fourier tests determine laws in the product norm. -/
theorem ext_wave {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t, (∫ x, wave t x ∂μ) = ∫ x, wave t x ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  let t := fun i => L (Pi.single i 1)
  have e (x : Vec d) : L x = ∑ i, t i * x i := by
    have hx : (∑ i, x i • (Pi.single i 1 : Vec d)) = x := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    refine (congrArg L hx.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [charFunDual_apply, e]
  exact h t

/-- Independent site noise projected to disjoint patches gives exactly
independent patch noise. Both laws use the same noiseless patch averages. -/
theorem project_noise (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2)) (z : Vec r) :
    (standard r).map (fun u => project m b (noisy w z u)) =
      (standard d).map (noisy w' (project m b z)) := by
  have hmap := Measure.map_map (μ := standard r) (project_measurable m b) (noisy_meas_at w z)
  refine hmap.symm.trans ?_
  rw [noise_map_pi, noise_map_pi]
  apply ext_wave
  intro t
  rw [integral_map (project_measurable m b).aemeasurable
    (wave_continuous t).aestronglyMeasurable]
  have h (x) : wave t (project m b x) = wave (frequency m b t) x := by
    unfold wave
    rw [frequency_apply]
  simp_rw [h]
  rw [gaussian_wave, gaussian_wave, frequency_apply, frequency_variance hm hk hd hw hw']

/-- Fixed-sample transfer works for arbitrary measurable real tests. -/
theorem project_integral {z : Vec r} {a : Vec d}
    (he : (standard r).map (fun u => project m b (noisy w z u)) =
      (standard d).map (noisy w' a))
    {h : Vec d → ℝ} (hh : Measurable h) :
    (∫ u, h (project m b (noisy w z u)) ∂standard r) =
      ∫ u, h (noisy w' a u) ∂standard d := by
  have h₁ : Measurable (fun u => project m b (noisy w z u)) :=
    (project_measurable m b).comp (noisy_meas_at w z)
  have h₂ := noisy_meas_at w' a
  have hx := integral_map (μ := standard r) h₁.aemeasurable hh.aestronglyMeasurable
  rw [he] at hx
  exact hx.symm.trans (integral_map h₂.aemeasurable hh.aestronglyMeasurable)

/-- Fubini for nonnegative real functions with integrable sections. The two
real integrals agree also when both are undefined in the Bochner sense. -/
theorem iterated_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {G : X × Y → ℝ}
    (hm : AEStronglyMeasurable G (μ.prod ν)) (hp : ∀ a, 0 ≤ G a)
    (hs : ∀ x, Integrable (fun y => G (x, y)) ν) :
    (∫ x, ∫ y, G (x, y) ∂ν ∂μ) = ∫ a, G a ∂μ.prod ν := by
  by_cases hi : Integrable G (μ.prod ν)
  · exact (integral_prod _ hi).symm
  have hn : ¬ Integrable (fun x => ∫ y, G (x, y) ∂ν) μ := by
    intro h
    apply hi
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ hs, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp _)] using h
  rw [integral_undef hn, integral_undef hi]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Any real target, with no bound or second moment hypothesis. For the
finite-risk version see `project_risk_integrable`. -/
theorem project_risk_of_map {μ : Measure Ω} [SFinite μ]
    {X : Ω → Vec r} {Z : Ω → Vec d} (hZ : Measurable Z)
    (he : ∀ᵐ φ ∂μ, (standard r).map (fun u => project m b (noisy w (X φ) u)) =
      (standard d).map (noisy w' (Z φ)))
    {f : Ω → ℝ} (hf : Measurable f) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    (∫ φ, ∫ u, (f φ - g (project m b (noisy w (X φ) u)))^2 ∂standard r ∂μ) =
      ∫ a, (f a.1 - g (observation w' Z a))^2 ∂μ.prod (standard d) := by
  let G := fun a : Ω × Vec d => (f a.1 - g (observation w' Z a))^2
  have hG : Measurable G :=
    ((hf.comp measurable_fst).sub (hg.comp (observation_meas w' hZ))).pow_const 2
  have hi (φ : Ω) : Integrable (fun u => G (φ, u)) (standard d) := by
    have hc : Measurable (fun u => G (φ, u)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound hc.aestronglyMeasurable ((|f φ| + M)^2)
      (ae_of_all _ fun u => ?_)
    unfold G
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add le_rfl (bg _))) 2
  refine Eq.trans ?_ (iterated_nonneg hG.aestronglyMeasurable (fun _ => sq_nonneg _) hi)
  apply integral_congr_ae
  filter_upwards [he] with φ hφ
  exact project_integral hφ (h := fun y => (f φ - g y)^2)
    ((measurable_const.sub hg).pow_const 2)

/-- The patch vector may be specified separately and identified almost
surely with the projection of the noiseless site values. -/
theorem project_risk (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {μ : Measure Ω} [SFinite μ] {X : Ω → Vec r} {Z : Ω → Vec d}
    (hZ : Measurable Z) (hXZ : ∀ᵐ φ ∂μ, project m b (X φ) = Z φ)
    {f : Ω → ℝ} (hf : Measurable f) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    (∫ φ, ∫ u, (f φ - g (project m b (noisy w (X φ) u)))^2 ∂standard r ∂μ) =
      ∫ a, (f a.1 - g (observation w' Z a))^2 ∂μ.prod (standard d) := by
  refine project_risk_of_map hZ ?_ hf hg bg
  filter_upwards [hXZ] with φ hφ
  rw [project_noise hm hk hd hw hw', hφ]

/-- The same risk when the full site noise is integrated in density form. -/
theorem project_density_risk (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {μ : Measure Ω} [SFinite μ] {X : Ω → Vec r} {Z : Ω → Vec d}
    (hZ : Measurable Z) (hXZ : ∀ᵐ φ ∂μ, project m b (X φ) = Z φ)
    {f : Ω → ℝ} (hf : Measurable f) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    (∫ φ, ∫ y, (f φ - g (project m b y))^2 * density w (X φ) y ∂volume ∂μ) =
      ∫ a, (f a.1 - g (observation w' Z a))^2 ∂μ.prod (standard d) := by
  refine Eq.trans ?_ (project_risk hm hk hd hw hw' hZ hXZ hf hg bg)
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  exact (noise_integral w (X φ) (h := fun y => (f φ - g (project m b y))^2)
    ((measurable_const.sub (hg.comp (project_measurable m b))).pow_const 2)).symm

/-- The pointwise law identity also holds when a particular version of Z is
identified with the projected vector almost everywhere. -/
theorem project_noise_ae (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {μ : Measure Ω} {X : Ω → Vec r} {Z : Ω → Vec d}
    (hXZ : ∀ᵐ φ ∂μ, project m b (X φ) = Z φ) :
    ∀ᵐ φ ∂μ, (standard r).map (fun u => project m b (noisy w (X φ) u)) =
      (standard d).map (noisy w' (Z φ)) := by
  filter_upwards [hXZ] with φ hφ
  rw [project_noise hm hk hd hw hw', hφ]

theorem noisy_risk_integrable {μ : Measure Ω} [IsFiniteMeasure μ] (v : Weight d)
    {Z : Ω → Vec d} (hZ : Measurable Z) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {g : Vec d → ℝ} (hg : Measurable g) {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    Integrable (fun a => (f a.1 - g (observation v Z a))^2) (μ.prod (standard d)) := by
  have hi : MemLp (fun a => g (observation v Z a)) 2 (μ.prod (standard d)) :=
    MemLp.of_bound (hg.comp (observation_meas v hZ)).aestronglyMeasurable M
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact bg _)
  exact ((hf.comp_fst (standard d)).sub hi).integrable_sq

/-- For a square-integrable target both products have finite risk. The
equality holds for any version of f, including a pin conditional mean. -/
theorem project_risk_integrable (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Vec r} {Z : Ω → Vec d}
    (hX : Measurable X) (hZ : Measurable Z) (hXZ : ∀ᵐ φ ∂μ, project m b (X φ) = Z φ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    Integrable (fun a => (f a.1 - g (project m b (observation w X a)))^2)
      (μ.prod (standard r)) ∧
    Integrable (fun a => (f a.1 - g (observation w' Z a))^2) (μ.prod (standard d)) ∧
    (∫ a, (f a.1 - g (project m b (observation w X a)))^2 ∂μ.prod (standard r)) =
      ∫ a, (f a.1 - g (observation w' Z a))^2 ∂μ.prod (standard d) := by
  have h₁ := noisy_risk_integrable w hX hf (hg.comp (project_measurable m b))
    (M := M) (fun _ => bg _)
  have h₂ := noisy_risk_integrable w' hZ hf hg bg
  refine ⟨h₁,h₂, (integral_prod _ h₁).trans (Eq.trans ?_ (integral_prod _ h₂).symm)⟩
  apply integral_congr_ae
  filter_upwards [project_noise_ae hm hk hd hw hw' hXZ] with φ hφ
  exact project_integral hφ (h := fun y => (f φ - g y)^2)
    ((measurable_const.sub hg).pow_const 2)

/-- Product tests transfer without any boundedness requirement on the
integrable sample factor. -/
theorem project_test {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Vec r} {Z : Ω → Vec d} (hX : Measurable X) (hZ : Measurable Z)
    (he : ∀ᵐ φ ∂μ, (standard r).map (fun u => project m b (noisy w (X φ) u)) =
      (standard d).map (noisy w' (Z φ)))
    {f : Ω → ℝ} (hf : Integrable f μ) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (bg : ∀ y, |g y| ≤ M) :
    (∫ a, f a.1 * g (project m b (observation w X a)) ∂μ.prod (standard r)) =
      ∫ a, f a.1 * g (observation w' Z a) ∂μ.prod (standard d) := by
  refine (average_out w hX hf (hg.comp (project_measurable m b))
    (M := M) (fun _ => bg _)).trans (Eq.trans ?_ (average_out w' hZ hf hg bg).symm)
  apply integral_congr_ae
  filter_upwards [he] with φ hφ
  exact congrArg (fun t => f φ * t) (project_integral hφ hg)

/-- The posterior computed from (F,Z) is the conditional mean given the
projection of the full noisy vector on the original site-noise space. -/
theorem project_condExp (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {P : ProbabilityMeasure Ω} {X : Ω → Vec r} {Z : Ω → Vec d}
    (hX : Measurable X) (hZ : Measurable Z)
    (hXZ : ∀ᵐ φ ∂P.toMeasure, project m b (X φ) = Z φ)
    {F : Ω → ℝ} (mF : Measurable F) {B : ℝ} (bF : ∀ᵐ φ ∂P.toMeasure, |F φ| ≤ B)
    {f : Ω → ℝ} (hf : Integrable f P.toMeasure) (ha : Agrees P.toMeasure Z f F) :
    (fun a => posterior B (parameters P F Z w') (project m b (observation w X a)))
      =ᵐ[P.toMeasure.prod (standard r)]
        (P.toMeasure.prod (standard r))[fun a => f a.1 |
          MeasurableSpace.comap (fun a => project m b (observation w X a)) inferInstance] := by
  obtain ⟨x,hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  let p := parameters P F Z w'
  have hy := (project_measurable m b).comp (observation_meas w hX)
  refine condExp_of_agrees (hf.comp_fst (standard r)) hy
    (posterior_meas hB p) (posterior_le hB p) ?_
  rintro g hg ⟨M,bg⟩
  have he := project_noise_ae hm hk hd hw hw' hXZ
  refine (project_test hX hZ he hf hg bg).trans
    ((tested_of_agrees w' hZ mF bF hf ha hg bg).trans ?_)
  have htest : Measurable (fun y => posterior B p y * g y) := (posterior_meas hB p).mul hg
  have hb (y) : |posterior B p y * g y| ≤ B * M := by
    rw [abs_mul]
    exact mul_le_mul (posterior_le hB p y) (bg y) (abs_nonneg _) hB
  have ht := project_test hX hZ he (integrable_const (1 : ℝ)) htest hb
  simp only [one_mul] at ht
  exact ht.symm

/-- The error term for `Denoise.risk_limsup` is integrable and its
expectation is the squared error of the projected site conditional mean. -/
theorem project_error (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {P : ProbabilityMeasure Ω} {X : Ω → Vec r} {Z : Ω → Vec d}
    (hX : Measurable X) (hZ : Measurable Z)
    (hXZ : ∀ᵐ φ ∂P.toMeasure, project m b (X φ) = Z φ)
    {F : Ω → ℝ} (mF : Measurable F) {B : ℝ} (bF : ∀ᵐ φ ∂P.toMeasure, |F φ| ≤ B)
    {f : Ω → ℝ} (hf : MemLp f 2 P.toMeasure) (ha : Agrees P.toMeasure Z f F) :
    Integrable (fun φ => ∫ u, (f φ - posterior B (parameters P F Z w')
      (noisy w' (Z φ) u))^2 ∂standard d) P.toMeasure ∧
    (∫ φ, ∫ u, (f φ - posterior B (parameters P F Z w') (noisy w' (Z φ) u))^2
      ∂standard d ∂P.toMeasure) =
      ∫ a, (f a.1 - (P.toMeasure.prod (standard r))[fun c => f c.1 |
        MeasurableSpace.comap (fun c => project m b (observation w X c)) inferInstance] a)^2
        ∂P.toMeasure.prod (standard r) := by
  obtain ⟨x,hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  let p := parameters P F Z w'
  obtain ⟨_,hi,he⟩ := project_risk_integrable hm hk hd hw hw' hX hZ hXZ hf
    (posterior_meas hB p) (posterior_le hB p)
  refine ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans (he.symm.trans ?_)⟩
  apply integral_congr_ae
  filter_upwards [project_condExp hm hk hd hw hw' hX hZ hXZ mF bF
    (hf.integrable (by norm_num)) ha] with a h
  exact congrArg (fun y => (f a.1 - y)^2) h

/-- For the full-pin conditional prediction, any bound for the projected
site-noise risk transfers to the denoised patch predictor with the same constant. -/
theorem project_denoise_pins (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : ∀ i l, i ≠ l → ∀ j, b i j * b l j = 0)
    (hw : ∀ j, w.val j = k * m j)
    (hw' : ∀ i, w'.val i = k / (∑ j, m j * (b i j)^2))
    {A : Type*} {s s₀ : MeasurableSpace A} {P : ProbabilityMeasure A} (hs : s ≤ s₀)
    {X : A → Vec r} {Z : A → Vec d} (hX : Measurable X) (hZ : Measurable[s] Z)
    (hXZ : ∀ᵐ φ ∂P.toMeasure, project m b (X φ) = Z φ)
    {F : A → ℝ} (mF : Measurable F) {B : ℝ} (bF : ∀ᵐ φ ∂P.toMeasure, |F φ| ≤ B)
    {f : A → ℝ} (he : f =ᵐ[P.toMeasure] P.toMeasure[F | s]) :
    (∫ φ, (f φ - predictor B (parameters P F Z w') (Z φ))^2 ∂P.toMeasure) ≤
      ∫ a, (f a.1 - (P.toMeasure.prod (standard r))[fun c => f c.1 |
        MeasurableSpace.comap (fun c => project m b (observation w X c)) inferInstance] a)^2
        ∂P.toMeasure.prod (standard r) := by
  have h2 : MemLp F 2 P.toMeasure := MemLp.of_bound mF.aestronglyMeasurable B
    (bF.mono fun x h => by rw [Real.norm_eq_abs]; exact h)
  have hf : MemLp f 2 P.toMeasure :=
    (memLp_congr_ae he).mpr (h2.condExp (by norm_num))
  have ha := agrees_of_condExp hs hZ (h2.integrable (by norm_num)) he
  obtain ⟨hi,hr⟩ := project_error hm hk hd hw hw' hX (hZ.mono hs le_rfl) hXZ mF bF hf ha
  obtain ⟨x,hx⟩ := bF.exists
  exact (denoise ((abs_nonneg _).trans hx) (parameters P F Z w') Z f hi).trans_eq hr

section Patch

/-- Specialization to the mass-normalized patch averages of Proposition 4.1.
A site outside all the selected patches is harmless. -/
def patchMass (m : Vec r) (s : Fin d → Finset (Fin r)) : Vec d :=
  fun i => ∑ j ∈ s i, m j

def patchRows (m : Vec r) (s : Fin d → Finset (Fin r)) : Fin d → Vec r :=
  fun i j => if j ∈ s i then (patchMass m s i)⁻¹ else 0

def sitePrecision (k : ℝ) (m : Vec r) (hk : 0 < k) (hm : ∀ j, 0 < m j) : Weight r :=
  ⟨fun j => k * m j, fun j => mul_pos hk (hm j)⟩

variable {s : Fin d → Finset (Fin r)}

theorem patchMass_pos (hm : ∀ j, 0 < m j) (hs : ∀ i, (s i).Nonempty) :
    ∀ i, 0 < patchMass m s i :=
  fun i => Finset.sum_pos (fun j _ => hm j) (hs i)

theorem patchRows_disjoint (m : Vec r)
    (hd : Pairwise (fun i l => Disjoint (s i) (s l))) :
    ∀ i l, i ≠ l → ∀ j, patchRows m s i j * patchRows m s l j = 0 := by
  intro i l hil j
  by_cases hj : j ∈ s i
  · have h : j ∉ s l := Finset.disjoint_left.mp (hd hil) hj
    simp [patchRows, h]
  · simp [patchRows, hj]

theorem project_patch (m : Vec r) (s : Fin d → Finset (Fin r)) (y : Vec r) (i : Fin d) :
    project m (patchRows m s) y i = (∑ j ∈ s i, m j * y j) / patchMass m s i := by
  rw [project, Finset.sum_div]
  refine (Finset.sum_subset (Finset.subset_univ (s i))
    (f := fun j => m j * patchRows m s i j * y j) ?_).symm.trans ?_
  · intro j _ hj
    simp [patchRows, hj]
  · exact Finset.sum_congr rfl fun j hj => by
      rw [patchRows, ite_eq_left hj, div_eq_mul_inv]
      ring

theorem patchRows_variance (hm : ∀ j, 0 < m j) (hs : ∀ i, (s i).Nonempty) (i : Fin d) :
    (∑ j, m j * (patchRows m s i j)^2) = (patchMass m s i)⁻¹ := by
  have hi := patchMass_pos hm hs i
  calc
    _ = ∑ j ∈ s i, m j * (patchRows m s i j)^2 := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [patchRows, hj]
    _ = ∑ j ∈ s i, m j * ((patchMass m s i)⁻¹)^2 :=
      Finset.sum_congr rfl fun j hj => by rw [patchRows, ite_eq_left hj]
    _ = patchMass m s i * ((patchMass m s i)⁻¹)^2 := by rw [← Finset.sum_mul]; rfl
    _ = _ := by field_simp

/-- In particular the noise variance on a patch is the reciprocal of
k times its mass, with no additional normalization factor. -/
theorem patch_noise (hm : ∀ j, 0 < m j) (hk : 0 < k)
    (hd : Pairwise (fun i l => Disjoint (s i) (s l))) (hs : ∀ i, (s i).Nonempty)
    (z : Vec r) :
    (standard r).map (fun u =>
      project m (patchRows m s) (noisy (sitePrecision k m hk hm) z u)) =
    (standard d).map (noisy (sitePrecision k (patchMass m s) hk (patchMass_pos hm hs))
      (project m (patchRows m s) z)) := by
  refine project_noise hm hk (patchRows_disjoint m hd) (fun _ => rfl) ?_ z
  intro i
  rw [patchRows_variance hm hs, div_inv_eq_mul]
  rfl

end Patch

end QuarticField.Posterior
end
