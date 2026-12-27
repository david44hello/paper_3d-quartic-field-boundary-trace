-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Denoise

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology ENNReal NNReal
namespace QuarticField.Posterior
open Denoise

variable {d : ℕ}

/-- Noise variance for one patch, with precision k times its mass. -/
def variance (w : Weight d) (i : Fin d) : ℝ≥0 := ⟨(w.val i)⁻¹, (inv_pos.mpr (w.property i)).le⟩

theorem variance_ne (w : Weight d) (i : Fin d) : variance w i ≠ 0 := by
  intro h
  have h0 : (w.val i)⁻¹ = 0 := congrArg NNReal.toReal h
  exact (inv_pos.mpr (w.property i)).ne' h0

theorem coord_map (w : Weight d) (z : Vec d) (i : Fin d) :
    (gaussianReal 0 1).map (fun u => z i + u / Real.sqrt (w.val i)) =
      gaussianReal (z i) (variance w i) := by
  have h : (fun u => z i + u / Real.sqrt (w.val i)) =
      (fun t => z i + t) ∘ (fun u => u / Real.sqrt (w.val i)) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_div_const,
    gaussianReal_map_const_add, zero_div, zero_add]
  congr 1
  apply NNReal.eq
  change (↑((1 : ℝ≥0) / NNReal.mk ((Real.sqrt (w.val i)) ^ 2) (sq_nonneg _)) : ℝ) =
    (w.val i)⁻¹
  simp [Real.sq_sqrt (w.property i).le]

theorem noise_map_pi (w : Weight d) (z : Vec d) :
    (standard d).map (noisy w z) = Measure.pi (fun i => gaussianReal (z i) (variance w i)) := by
  let f := fun i (u : ℝ) => z i + u / Real.sqrt (w.val i)
  have hm : ∀ i, AEMeasurable (f i) (gaussianReal 0 1) :=
    fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable
  exact (Measure.pi_map_pi hm).trans (congrArg Measure.pi (funext (coord_map w z)))

def normalizer (w : Weight d) : ℝ :=
  ∏ i, (Real.sqrt (2 * Real.pi * (variance w i : ℝ)))⁻¹

def density (w : Weight d) (z y : Vec d) : ℝ :=
  normalizer w * likelihood w y z

theorem normalizer_pos (w : Weight d) : 0 < normalizer w := by
  refine Finset.prod_pos fun i _ => ?_
  have hv : 0 < (variance w i : ℝ) := inv_pos.mpr (w.property i)
  positivity

theorem density_pos (w : Weight d) (z y : Vec d) : 0 < density w z y :=
  mul_pos (normalizer_pos w) (likelihood_pos w y z)

theorem density_prod (w : Weight d) (z y : Vec d) :
    density w z y = ∏ i, gaussianPDFReal (z i) (variance w i) (y i) := by
  unfold density normalizer likelihood gaussianPDFReal
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  change -(w.val i * (y i - z i)^2) / 2 = -(y i - z i)^2 / (2 * (w.val i)⁻¹)
  have h := (w.property i).ne'
  field_simp

theorem density_cont (w : Weight d) :
    Continuous (fun t : Vec d × Vec d => density w t.1 t.2) := by
  unfold density likelihood
  fun_prop

theorem density_one (w : Weight d) (z : Vec d) : (∫ y, density w z y) = 1 := by
  simp_rw [density_prod]
  rw [volume_pi, integral_fintype_prod_eq_prod
    (fun i => gaussianPDFReal (z i) (variance w i))]
  exact Finset.prod_eq_one fun i _ => integral_gaussianPDFReal_eq_one _ (variance_ne w i)

theorem density_integrable (w : Weight d) (z : Vec d) : Integrable (density w z) := by
  by_contra hn
  exact one_ne_zero ((density_one w z).symm.trans (integral_undef hn))

theorem rect_integral (w : Weight d) (z : Vec d) (s : Fin d → Set ℝ) :
    (∫ y in univ.pi s, density w z y) =
      ∏ i, ∫ t in s i, gaussianPDFReal (z i) (variance w i) t := by
  simp_rw [density_prod]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun i => gaussianPDFReal (z i) (variance w i))]

/-- The exact density of the diagonally scaled and translated standard noise.
The dimension can be zero. -/
theorem noise_map (w : Weight d) (z : Vec d) :
    (standard d).map (noisy w z) =
      volume.withDensity (fun y => ENNReal.ofReal (density w z y)) := by
  rw [noise_map_pi]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable w z).integrableOn
      (ae_of_all _ fun y => (density_pos w z y).le), rect_integral,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
      (fun t => gaussianPDFReal_nonneg (z i) (variance w i) t))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply _ (variance_ne w i),
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal _ _).integrableOn
      (ae_of_all _ fun t => gaussianPDFReal_nonneg _ _ t)]
  rfl

theorem noisy_meas (w : Weight d) :
    Measurable (fun x : Vec d × Vec d => noisy w x.1 x.2) := by
  unfold noisy
  fun_prop

theorem density_integral_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ρ : X → ℝ} (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) (g : X → ℝ) :
    (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, g x * ρ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (by simp)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp x).le, mul_comm])

theorem density_integrable_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ρ : X → ℝ} (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) (g : X → ℝ) :
    Integrable g (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) ↔
      Integrable (fun x => g x * ρ x) μ := by
  rw [integrable_withDensity_iff hm.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hp _).le]

theorem change_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} {ρ : Y → ℝ}
    (hφ : Measurable φ) (hd : Measurable ρ) (hp : ∀ y, 0 < ρ y)
    (he : μ.map φ = ν.withDensity (fun y => ENNReal.ofReal (ρ y)))
    {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (φ x) ∂μ) = ∫ y, g y * ρ y ∂ν := by
  have h := (integral_map (μ := μ) hφ.aemeasurable hg.aestronglyMeasurable).symm
  rw [he] at h
  exact h.trans (density_integral_real ν hd hp g)

theorem change_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} {ρ : Y → ℝ}
    (hφ : Measurable φ) (hd : Measurable ρ) (hp : ∀ y, 0 < ρ y)
    (he : μ.map φ = ν.withDensity (fun y => ENNReal.ofReal (ρ y)))
    {g : Y → ℝ} (hg : Measurable g) (hi : Integrable (g ∘ φ) μ) :
    Integrable (fun y => g y * ρ y) ν := by
  have h := (integrable_map_measure hg.aestronglyMeasurable
    (hφ.aemeasurable (μ := μ))).mpr hi
  rw [he] at h
  exact (density_integrable_real ν hd hp g).mp h

theorem density_meas (w : Weight d) (z : Vec d) : Measurable (density w z) := by
  unfold density likelihood
  fun_prop

theorem noisy_meas_at (w : Weight d) (z : Vec d) : Measurable (noisy w z) := by
  unfold noisy
  fun_prop

/-- The change of variables for real tests under the common noise. -/
theorem noise_integral (w : Weight d) (z : Vec d) {h : Vec d → ℝ}
    (hh : Measurable h) :
    (∫ u, h (noisy w z u) ∂standard d) = ∫ y, h y * density w z y := by
  exact change_integral (μ := standard d) (ν := volume)
    (φ := noisy w z) (ρ := density w z) (g := h) (noisy_meas_at w z)
    (density_meas w z) (density_pos w z) (noise_map w z) hh

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second component of the product space supplies independent noise. -/
def observation (w : Weight d) (Z : Ω → Vec d) (a : Ω × Vec d) : Vec d :=
  noisy w (Z a.1) a.2

theorem observation_meas (w : Weight d) {Z : Ω → Vec d} (hZ : Measurable Z) :
    Measurable (observation w Z) :=
  (noisy_meas w).comp ((hZ.comp measurable_fst).prodMk measurable_snd)

/-- Joint law of the original sample and its noisy patch averages. -/
theorem joint_map (μ : Measure Ω) (w : Weight d) {Z : Ω → Vec d} (hZ : Measurable Z) :
    (μ.prod (standard d)).map (fun a => (a.1, observation w Z a)) =
      (μ.prod volume).withDensity (fun a => ENNReal.ofReal (density w (Z a.1) a.2)) := by
  have hm := measurable_fst.prodMk (observation_meas w hZ)
  have hd : Measurable (fun a : Ω × Vec d => ENNReal.ofReal (density w (Z a.1) a.2)) :=
    ((density_cont w).measurable.comp
      ((hZ.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (hd.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : MeasurableSet (Prod.mk x ⁻¹' s) := (measurable_const.prodMk measurable_id) hs
  have hn := noisy_meas_at w (Z x)
  change standard d (noisy w (Z x) ⁻¹' (Prod.mk x ⁻¹' s)) = _
  rw [← Measure.map_apply hn hx, noise_map, withDensity_apply _ hx, ← lintegral_indicator hx]
  refine lintegral_congr fun y => ?_
  by_cases h : (x, y) ∈ s
  · rw [indicator_of_mem (show y ∈ Prod.mk x ⁻¹' s from h), indicator_of_mem h]
  · rw [indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' s from h), indicator_of_notMem h]

theorem density_joint_meas (w : Weight d) {Z : Ω → Vec d} (hZ : Measurable Z) :
    Measurable (fun a : Ω × Vec d => density w (Z a.1) a.2) := by
  unfold density likelihood
  fun_prop

/-- Integrate over the sample first, with the observation held fixed. -/
theorem integrate_joint {μ : Measure Ω} [SFinite μ] (w : Weight d)
    {Z : Ω → Vec d} (hZ : Measurable Z) {g : Ω × Vec d → ℝ} (hg : Measurable g)
    (hi : Integrable (fun a => g (a.1, observation w Z a)) (μ.prod (standard d))) :
    (∫ a, g (a.1, observation w Z a) ∂μ.prod (standard d)) =
      ∫ y, ∫ x, g (x, y) * density w (Z x) y ∂μ := by
  have hm := measurable_fst.prodMk (observation_meas w hZ)
  have hd := density_joint_meas w hZ
  have hp (a : Ω × Vec d) : 0 < density w (Z a.1) a.2 := density_pos w (Z a.1) a.2
  have hj := change_integrable (μ := μ.prod (standard d)) (ν := μ.prod volume)
    (g := g) hm hd hp (joint_map μ w hZ) hg hi
  exact (change_integral (μ := μ.prod (standard d)) (ν := μ.prod volume)
    (g := g) hm hd hp (joint_map μ w hZ) hg).trans (integral_prod_symm _ hj)

/-- A product of a sample observable and a bounded measurable observation test. -/
theorem test_integral {μ : Measure Ω} [IsProbabilityMeasure μ] (w : Weight d)
    {Z : Ω → Vec d} (hZ : Measurable Z) {F : Ω → ℝ} (mF : Measurable F)
    (iF : Integrable F μ) {h : Vec d → ℝ} (mh : Measurable h)
    {M : ℝ} (bh : ∀ y, |h y| ≤ M) :
    (∫ a, F a.1 * h (observation w Z a) ∂μ.prod (standard d)) =
      ∫ y, (∫ x, F x * likelihood w y (Z x) ∂μ) * (h y * normalizer w) := by
  have hi := (iF.comp_fst (standard d)).mul_bdd
    (mh.comp (observation_meas w hZ)).aestronglyMeasurable (c := M)
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact bh _)
  refine (integrate_joint w hZ (g := fun a => F a.1 * h a.2)
    ((mF.comp measurable_fst).mul (mh.comp measurable_snd)) hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [density]
  ring

/-- The joint law supplied to Denoise is the actual law of (F,Z). -/
def parameters (P : ProbabilityMeasure Ω) (F : Ω → ℝ) (Z : Ω → Vec d)
    (w : Weight d) : Param d :=
  (P.map (fun x => (F x, Z x)), w)

theorem posterior_meas {B : ℝ} (hB : 0 ≤ B) (p : Param d) :
    Measurable (posterior B p) :=
  ((posterior_cont hB).comp ((continuous_const (y := p)).prodMk continuous_id)).measurable

variable {P : ProbabilityMeasure Ω} {Z : Ω → Vec d} {F : Ω → ℝ} {B : ℝ}

theorem posterior_balance (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B) (y : Vec d) :
    posterior B (parameters P F Z w) y * (∫ x, likelihood w y (Z x) ∂P.toMeasure) =
      ∫ x, F x * likelihood w y (Z x) ∂P.toMeasure := by
  let p := parameters P F Z w
  have hc : Continuous (fun a : ℝ × Vec d => likelihood w y a.2) :=
    likelihood_cont.comp (continuous_id.prodMk (continuous_const (y := (w, y))))
  have hd : denom p y = ∫ x, likelihood w y (Z x) ∂P.toMeasure := by
    unfold denom
    exact integral_map (mF.prodMk hZ).aemeasurable hc.aestronglyMeasurable
  have hb : ∀ᵐ a ∂p.1.toMeasure, |a.1| ≤ B := by
    change ∀ᵐ a ∂P.toMeasure.map (fun x => (F x, Z x)), |a.1| ≤ B
    exact (ae_map_iff (mF.prodMk hZ).aemeasurable
      (measurableSet_le measurable_fst.abs measurable_const)).mpr bF
  rw [← hd, posterior_eq p hb, div_mul_cancel₀ _ (denom_pos p y).ne']
  exact integral_map (mF.prodMk hZ).aemeasurable
    (measurable_fst.mul hc.measurable).aestronglyMeasurable

/-- The posterior formed from the true observable is its conditional mean,
tested against every bounded measurable function of the noisy observation. -/
theorem tested (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    {h : Vec d → ℝ} (mh : Measurable h) {M : ℝ} (bh : ∀ y, |h y| ≤ M) :
    (∫ a, F a.1 * h (observation w Z a) ∂P.toMeasure.prod (standard d)) =
    ∫ a, posterior B (parameters P F Z w) (observation w Z a) * h (observation w Z a)
      ∂P.toMeasure.prod (standard d) := by
  obtain ⟨x,hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  have iF := Integrable.of_bound mF.aestronglyMeasurable B
    (bF.mono fun x h => by rw [Real.norm_eq_abs]; exact h)
  let p := parameters P F Z w
  have hr : Measurable (fun y => posterior B p y * h y) := (posterior_meas hB p).mul mh
  have br (y) : |posterior B p y * h y| ≤ B * M := by
    rw [abs_mul]
    exact mul_le_mul (posterior_le hB p y) (bh y) (abs_nonneg _) hB
  have ht := test_integral w hZ measurable_const
    (integrable_const (μ := P.toMeasure) (1 : ℝ)) hr br
  simp only [one_mul] at ht
  refine (test_integral w hZ mF iF mh bh).trans (Eq.trans ?_ ht.symm)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [p]
  rw [← posterior_balance w hZ mF bF y]
  ring

/-- Agreement at the level of noiseless observations, expressed without
choosing a version of either conditional expectation. -/
def Agrees (μ : Measure Ω) (Z : Ω → Vec d) (f F : Ω → ℝ) : Prop :=
  ∀ g : Vec d → ℝ, Measurable g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
    (∫ x, f x * g (Z x) ∂μ) = ∫ x, F x * g (Z x) ∂μ

/-- Averaging a bounded test against the shift of the common noise gives
a bounded measurable function of the original patch averages. -/
theorem averaged_test (w : Weight d) {h : Vec d → ℝ} (mh : Measurable h)
    {M : ℝ} (bh : ∀ y, |h y| ≤ M) :
    Measurable (fun z => ∫ u, h (noisy w z u) ∂standard d) ∧
    ∀ z, |∫ u, h (noisy w z u) ∂standard d| ≤ M := by
  constructor
  · exact (StronglyMeasurable.integral_prod_right (ν := standard d)
      (f := fun z u => h (noisy w z u)) (mh.comp (noisy_meas w)).stronglyMeasurable).measurable
  · intro z
    have hi := norm_integral_le_of_norm_le_const (μ := standard d)
      (f := fun u => h (noisy w z u)) (C := M)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact bh _)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hi

theorem average_out {μ : Measure Ω} [IsProbabilityMeasure μ] (w : Weight d)
    (hZ : Measurable Z) {f : Ω → ℝ} (hf : Integrable f μ) {h : Vec d → ℝ}
    (mh : Measurable h) {M : ℝ} (bh : ∀ y, |h y| ≤ M) :
    (∫ a, f a.1 * h (observation w Z a) ∂μ.prod (standard d)) =
      ∫ x, f x * (∫ u, h (noisy w (Z x) u) ∂standard d) ∂μ := by
  have hi := (hf.comp_fst (standard d)).mul_bdd
    (mh.comp (observation_meas w hZ)).aestronglyMeasurable (c := M)
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact bh _)
  refine (integral_prod _ hi).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact integral_const_mul (f x) (fun u => h (noisy w (Z x) u))

/-- The same noisy posterior predicts an integrable f which agrees with F
on all tests of Z. No measurability of f with respect to Z is required. -/
theorem tested_of_agrees (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    {f : Ω → ℝ} (hf : Integrable f P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    {h : Vec d → ℝ} (mh : Measurable h) {M : ℝ} (bh : ∀ y, |h y| ≤ M) :
    (∫ a, f a.1 * h (observation w Z a) ∂P.toMeasure.prod (standard d)) =
    ∫ a, posterior B (parameters P F Z w) (observation w Z a) * h (observation w Z a)
      ∂P.toMeasure.prod (standard d) := by
  have iF := Integrable.of_bound mF.aestronglyMeasurable B
    (bF.mono fun x h => by rw [Real.norm_eq_abs]; exact h)
  obtain ⟨hm,hb⟩ := averaged_test w mh bh
  refine Eq.trans ?_ (tested w hZ mF bF mh bh)
  rw [average_out w hZ hf mh bh, average_out w hZ iF mh bh]
  exact ha _ hm ⟨M,hb⟩

/-- Bounded measurable tests characterize conditional expectation with
respect to the sigma algebra generated by the observation. -/
theorem condExp_of_agrees {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hZ : Measurable Z)
    {r : Vec d → ℝ} (hr : Measurable r) (br : ∀ z, |r z| ≤ B)
    (ha : Agrees μ Z f (fun x => r (Z x))) :
    (fun x => r (Z x)) =ᵐ[μ] μ[f | MeasurableSpace.comap Z inferInstance] := by
  have hi : Integrable (fun x => r (Z x)) μ :=
    Integrable.of_bound (hr.comp hZ).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact br _)
  have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hZ) hf
    (fun _ _ _ => hi.integrableOn) ?_ (hr.comp hm).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let g := t.indicator (fun _ => (1 : ℝ))
  have hg : ∀ z, |g z| ≤ 1 := by
    intro z
    by_cases h : z ∈ t <;> simp [g,h]
  have he (v : Ω → ℝ) :
      (∫ x, v x * g (Z x) ∂μ) = ∫ x in Z ⁻¹' t, v x ∂μ := by
    rw [← integral_indicator (hZ ht)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : Z x ∈ t <;> simp [g, hx])
  exact (he _).symm.trans ((ha g (measurable_const.indicator ht) ⟨1,hg⟩).symm.trans (he _))

/-- The posterior is a version of the conditional expectation of the full
pin prediction f given the noisy patch averages. -/
theorem condExp_of_prediction (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    {f : Ω → ℝ} (hf : Integrable f P.toMeasure) (ha : Agrees P.toMeasure Z f F) :
    (fun a => posterior B (parameters P F Z w) (observation w Z a))
      =ᵐ[P.toMeasure.prod (standard d)]
      (P.toMeasure.prod (standard d))[fun a => f a.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] := by
  obtain ⟨x,hx⟩ := bF.exists
  have hB := (abs_nonneg _).trans hx
  refine condExp_of_agrees (hf.comp_fst (standard d)) (observation_meas w hZ)
    (posterior_meas hB _) (posterior_le hB _) ?_
  rintro h mh ⟨M,bh⟩
  exact tested_of_agrees w hZ mF bF hf ha mh bh

/-- Special case for the true observable, with no pin predictor required. -/
theorem condExp_true (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B) :
    (fun a => posterior B (parameters P F Z w) (observation w Z a))
      =ᵐ[P.toMeasure.prod (standard d)]
      (P.toMeasure.prod (standard d))[fun a => F a.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] := by
  have iF := Integrable.of_bound mF.aestronglyMeasurable B
    (bF.mono fun x h => by rw [Real.norm_eq_abs]; exact h)
  exact condExp_of_prediction w hZ mF bF iF (fun _ _ _ => rfl)

/-- If the patch averages are read from the full pins, the pin conditional
mean agrees automatically against all tests of Z. Versions are immaterial. -/
theorem agrees_of_condExp {X : Type*} {m m₀ : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {Z : X → Vec d} (hZ : Measurable[m] Z) {F : X → ℝ} (iF : Integrable F μ) {f : X → ℝ}
    (he : f =ᵐ[μ] μ[F | m]) : Agrees μ Z f F := by
  rintro g mg ⟨M,bg⟩
  let H := fun x => g (Z x)
  have hH : StronglyMeasurable[m] H := (mg.comp hZ).stronglyMeasurable
  have hi : Integrable (F * H) μ := iF.mul_bdd (hH.mono hm).aestronglyMeasurable
    (c := M) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bg _)
  have ht : μ[F * H | m] =ᵐ[μ] μ[F | m] * H :=
    condExp_mul_of_stronglyMeasurable_right hH hi iF
  have h : f * H =ᵐ[μ] μ[F * H | m] := (he.mul EventuallyEq.rfl).trans ht.symm
  exact (integral_congr_ae h).trans (integral_condExp hm)

/-- The noisy error in the form needed by `Denoise.risk_limsup`. Its
integral is exactly the conditional mean squared error on the product. -/
theorem noise_error (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    {f : Ω → ℝ} (hf : Integrable f P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    (hi : Integrable (fun a => (f a.1 -
      (P.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2)
      (P.toMeasure.prod (standard d))) :
    Integrable (fun x => ∫ u, (f x - posterior B (parameters P F Z w)
      (noisy w (Z x) u))^2 ∂standard d) P.toMeasure ∧
    (∫ x, ∫ u, (f x - posterior B (parameters P F Z w) (noisy w (Z x) u))^2
      ∂standard d ∂P.toMeasure) =
      ∫ a, (f a.1 - (P.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2
        ∂P.toMeasure.prod (standard d) := by
  let p := parameters P F Z w
  let R := fun a => posterior B p (observation w Z a)
  let G := fun a : Ω × Vec d => (f a.1 - R a)^2
  have he : G =ᵐ[P.toMeasure.prod (standard d)] (fun a => (f a.1 -
      (P.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2) := by
    filter_upwards [condExp_of_prediction w hZ mF bF hf ha] with a he
    exact congrArg (fun r => (f a.1 - r)^2) he
  have hg : Integrable G (P.toMeasure.prod (standard d)) := hi.congr he.symm
  exact ⟨hg.integral_prod_left, (integral_prod _ hg).symm.trans (integral_congr_ae he)⟩

/-- Turn an integrable squared error for the conditional mean on the noisy
product space into a bound for the denoised predictor on the original space. -/
theorem denoise_condExp (w : Weight d) (hZ : Measurable Z) (mF : Measurable F)
    (bF : ∀ᵐ x ∂P.toMeasure, |F x| ≤ B)
    {f : Ω → ℝ} (hf : Integrable f P.toMeasure) (ha : Agrees P.toMeasure Z f F)
    (hi : Integrable (fun a => (f a.1 -
      (P.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2)
      (P.toMeasure.prod (standard d))) :
    (∫ x, (f x - predictor B (parameters P F Z w) (Z x))^2 ∂P.toMeasure) ≤
      ∫ a, (f a.1 - (P.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2
        ∂P.toMeasure.prod (standard d) := by
  obtain ⟨x,hx⟩ := bF.exists
  obtain ⟨hi',he⟩ := noise_error w hZ mF bF hf ha hi
  exact (denoise ((abs_nonneg _).trans hx) (parameters P F Z w) Z f hi').trans_eq he

/-- The full-pin case of the de-noising inequality. A bounded F supplies
all square integrability, including for an arbitrary version of its pin
conditional mean. The noisy error estimate enters as a hypothesis. -/
theorem denoise_pins {X : Type*} {m m₀ : MeasurableSpace X}
    {Q : ProbabilityMeasure X} (w : Weight d) (hm : m ≤ m₀)
    {Z : X → Vec d} (hZ : Measurable[m] Z)
    {F : X → ℝ} (mF : Measurable F) (bF : ∀ᵐ x ∂Q.toMeasure, |F x| ≤ B)
    {f : X → ℝ} (he : f =ᵐ[Q.toMeasure] Q.toMeasure[F | m]) :
    (∫ x, (f x - predictor B (parameters Q F Z w) (Z x))^2 ∂Q.toMeasure) ≤
      ∫ a, (f a.1 - (Q.toMeasure.prod (standard d))[fun b => f b.1 |
        MeasurableSpace.comap (observation w Z) inferInstance] a)^2
        ∂Q.toMeasure.prod (standard d) := by
  have h2 : MemLp F 2 Q.toMeasure := MemLp.of_bound mF.aestronglyMeasurable B
    (bF.mono fun x h => by rw [Real.norm_eq_abs]; exact h)
  have hf : MemLp f 2 Q.toMeasure :=
    (memLp_congr_ae he).mpr (h2.condExp (by norm_num))
  have ha := agrees_of_condExp hm hZ (h2.integrable (by norm_num)) he
  have hp := hf.comp_fst (standard d)
  refine denoise_condExp w (hZ.mono hm le_rfl) mF bF (hf.integrable (by norm_num)) ha ?_
  exact (hp.sub (hp.condExp (m := MeasurableSpace.comap (observation w Z) inferInstance)
    (by norm_num))).integrable_sq

end QuarticField.Posterior
end
