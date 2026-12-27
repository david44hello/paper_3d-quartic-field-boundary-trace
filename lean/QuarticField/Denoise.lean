-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ProductTight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Denoise

open TopologicalSpace

/-- Joint continuity in a weakly varying law and an auxiliary parameter.
Taking a product with a point mass makes the test function fixed. -/
theorem joint_integral {X P : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [TopologicalSpace P] [SecondCountableTopology P] [PseudoMetrizableSpace P]
    (g : X × P → ℝ) (hg : Continuous g) (C : ℝ) (hb : ∀ x, |g x| ≤ C) :
    Continuous (fun a : ProbabilityMeasure X × P => ∫ x, g (x, a.2) ∂a.1.toMeasure) := by
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let δ : P → ProbabilityMeasure P := fun p => ⟨Measure.dirac p, inferInstance⟩
  have hd : Continuous δ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun i => ∫ x, f x ∂Measure.dirac i) (𝓝 p)
      (𝓝 (∫ x, f x ∂Measure.dirac p))
    simp only [integral_dirac' f _ f.continuous.stronglyMeasurable]
    exact f.continuous.tendsto p
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hg C
    (fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hp : Continuous (fun a : ProbabilityMeasure X × P => a.1.prod (δ a.2)) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_fst.prodMk (hd.comp continuous_snd))
  refine ((ProbabilityMeasure.continuous_integral G).comp hp).congr fun a => ?_
  change (∫ x, G x ∂(a.1.prod (δ a.2)).toMeasure) = _
  rw [ProbabilityMeasure.toMeasure_prod]
  change (∫ x, G x ∂(a.1.toMeasure.prod (Measure.dirac a.2))) = _
  rw [Measure.prod_dirac, integral_map (show Measurable (fun x : X => (x, a.2)) by
    exact measurable_id.prodMk measurable_const).aemeasurable
    G.continuous.measurable.aestronglyMeasurable]
  rfl

abbrev Law (d : ℕ) := ProbabilityMeasure (ℝ × Vec d)
abbrev Weight (d : ℕ) := {w : Vec d // ∀ i, 0 < w i}
abbrev Param (d : ℕ) := Law d × Weight d

variable {d : ℕ}

/-- The precision is k times the patch mass. The common normalizing
factor of the Gaussian density cancels in the posterior. -/
def likelihood (w : Weight d) (y z : Vec d) : ℝ :=
  Real.exp (-(∑ i, w.val i * (y i - z i)^2) / 2)

theorem likelihood_pos (w : Weight d) (y z : Vec d) : 0 < likelihood w y z :=
  Real.exp_pos _

theorem likelihood_le (w : Weight d) (y z : Vec d) : likelihood w y z ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (w.property i).le
      (sq_nonneg _))) (by norm_num)

theorem likelihood_cont :
    Continuous (fun a : (ℝ × Vec d) × (Weight d × Vec d) =>
      likelihood a.2.1 a.2.2 a.1.2) := by
  unfold likelihood
  apply Continuous.rexp
  apply Continuous.div_const
  apply Continuous.neg
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
  · exact (continuous_apply i).comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
  · fun_prop

/-- Clipping permits the use of bounded continuous tests on the ambient
joint space even though the first coordinate itself is unbounded. -/
def clip (B x : ℝ) : ℝ := max (-B) (min x B)

theorem clip_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clip B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eq {B x : ℝ} (h : |x| ≤ B) : clip B x = x := by
  rw [clip, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

def denom (p : Param d) (y : Vec d) : ℝ :=
  ∫ x, likelihood p.2 y x.2 ∂p.1.toMeasure

def numer (B : ℝ) (p : Param d) (y : Vec d) : ℝ :=
  ∫ x, clip B x.1 * likelihood p.2 y x.2 ∂p.1.toMeasure

def posterior (B : ℝ) (p : Param d) (y : Vec d) : ℝ :=
  numer B p y / denom p y

theorem denom_cont :
    Continuous (fun a : Param d × Vec d => denom a.1 a.2) := by
  have h := joint_integral _ (likelihood_cont (d := d)) 1 fun x => by
    rw [abs_of_pos (likelihood_pos _ _ _)]
    exact likelihood_le _ _ _
  exact h.comp (show Continuous (fun a : Param d × Vec d => (a.1.1, a.1.2, a.2)) by fun_prop)

theorem numer_cont {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun a : Param d × Vec d => numer B a.1 a.2) := by
  have hc : Continuous (fun x : (ℝ × Vec d) × (Weight d × Vec d) => clip B x.1.1) := by
    unfold clip
    fun_prop
  have h := joint_integral _ (hc.mul likelihood_cont) B fun x => by
    simp only [Pi.mul_apply, abs_mul, abs_of_pos (likelihood_pos _ _ _)]
    exact (mul_le_mul (clip_le hB _) (likelihood_le _ _ _) (likelihood_pos _ _ _).le
      hB).trans_eq (mul_one _)
  exact h.comp (show Continuous (fun a : Param d × Vec d => (a.1.1, a.1.2, a.2)) by fun_prop)

theorem likelihood_int (p : Param d) (y : Vec d) :
    Integrable (fun x => likelihood p.2 y x.2) p.1.toMeasure := by
  have hc : Continuous (fun x : ℝ × Vec d => likelihood p.2 y x.2) :=
    likelihood_cont.comp (continuous_id.prodMk (continuous_const (y := (p.2, y))))
  exact Integrable.of_bound (μ := p.1.toMeasure) hc.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (likelihood_pos _ _ _)]
      exact likelihood_le _ _ _)

theorem positive_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ x, 0 < g x) :
    0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hg x).le) hi]
  have hs : Function.support g = univ := eq_univ_of_forall fun x => (hg x).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

theorem denom_pos (p : Param d) (y : Vec d) : 0 < denom p y :=
  positive_mean (likelihood_int p y) (fun x => likelihood_pos p.2 y x.2)

theorem posterior_cont {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun a : Param d × Vec d => posterior B a.1 a.2) :=
  (numer_cont hB).div denom_cont (fun _ => (denom_pos _ _).ne')

theorem posterior_le {B : ℝ} (hB : 0 ≤ B) (p : Param d) (y : Vec d) :
    |posterior B p y| ≤ B := by
  have hi := likelihood_int p y
  rw [posterior, abs_div, abs_of_pos (denom_pos _ _), div_le_iff₀ (denom_pos _ _),
    denom, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul B) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihood_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (clip_le hB _) (likelihood_pos _ _ _).le

theorem posterior_eq {B : ℝ} (p : Param d)
    (h : ∀ᵐ x ∂p.1.toMeasure, |x.1| ≤ B) (y : Vec d) :
    posterior B p y =
      (∫ x, x.1 * likelihood p.2 y x.2 ∂p.1.toMeasure) / denom p y := by
  unfold posterior numer
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [clip_eq hx]

/-- Independent standard normal coordinates, shared across all meshes. -/
def standard (d : ℕ) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)

instance standard_probability (d : ℕ) : IsProbabilityMeasure (standard d) := by
  unfold standard
  infer_instance

def noisy (w : Weight d) (z u : Vec d) : Vec d :=
  fun i => z i + u i / Real.sqrt (w.val i)

theorem noisy_cont : Continuous (fun x : (Param d × Vec d) × Vec d =>
    noisy x.1.1.2 x.1.2 x.2) := by
  apply continuous_pi
  intro i
  unfold noisy
  refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop) ?_ ?_)
  · exact Real.continuous_sqrt.comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))))
  · exact fun x => (Real.sqrt_pos.mpr (x.1.1.2.property i)).ne'

def predictor (B : ℝ) (p : Param d) (z : Vec d) : ℝ :=
  ∫ u, posterior B p (noisy p.2 z u) ∂standard d

theorem predictor_le {B : ℝ} (hB : 0 ≤ B) (p : Param d) (z : Vec d) :
    |predictor B p z| ≤ B := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (μ := standard d)
    (f := fun u => posterior B p (noisy p.2 z u)) (integrable_const B)
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact posterior_le hB _ _)
  simpa [predictor] using h

theorem noisy_posterior_cont {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun x : (Param d × Vec d) × Vec d =>
      posterior B x.1.1 (noisy x.1.1.2 x.1.2 x.2)) :=
  (posterior_cont hB).comp ((continuous_fst.comp continuous_fst).prodMk noisy_cont)

theorem predictor_cont {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun a : Param d × Vec d => predictor B a.1 a.2) := by
  have hc := noisy_posterior_cont (d := d) hB
  unfold predictor
  refine continuous_of_dominated (bound := fun _ => B)
    (fun x => (hc.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun u => ?_) (integrable_const B)
    (ae_of_all _ fun u => ?_)
  · rw [Real.norm_eq_abs]
    exact posterior_le hB _ _
  · exact hc.comp (continuous_id.prodMk (continuous_const (y := u)))

theorem local_limit {P : Type*} [TopologicalSpace P] {p : ℕ → P} {q : P}
    (hp : Tendsto p atTop (𝓝 q)) {f : P → Vec d → ℝ}
    (hf : Continuous (fun a : P × Vec d => f a.1 a.2)) :
    TendstoLocallyUniformly (fun n => f (p n)) (f q) atTop := by
  let g : C(P × Vec d, ℝ) := ⟨_, hf⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((g.curry.continuous.tendsto q).comp hp)

theorem predictor_limit {B : ℝ} (hB : 0 ≤ B) {μ : ℕ → Law d} {ν : Law d}
    (hμ : Tendsto μ atTop (𝓝 ν)) {w : ℕ → Weight d} {v : Weight d}
    (hw : ∀ i, Tendsto (fun n => (w n).val i) atTop (𝓝 (v.val i))) :
    TendstoLocallyUniformly (fun n => predictor B (μ n, w n)) (predictor B (ν, v)) atTop :=
  local_limit (f := predictor B) (hμ.prodMk_nhds
    (show Tendsto w atTop (𝓝 v) from tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr hw)))
    (predictor_cont hB)

/-- Jensen's inequality at a fixed value of the noiseless observations. -/
theorem denoise_sq {B : ℝ} (hB : 0 ≤ B) (p : Param d) (z : Vec d) (t : ℝ) :
    (t - predictor B p z)^2 ≤
      ∫ u, (t - posterior B p (noisy p.2 z u))^2 ∂standard d := by
  let g := fun u => posterior B p (noisy p.2 z u)
  have hc : Continuous g := (noisy_posterior_cont hB).comp
    ((continuous_const (y := (p, z))).prodMk continuous_id)
  have hi : Integrable g (standard d) := Integrable.of_bound hc.aestronglyMeasurable B
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact posterior_le hB _ _)
  have hj : Integrable (fun u => (t - g u)^2) (standard d) := by
    refine Integrable.of_bound (by fun_prop) ((|t| + B)^2) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub t (g u)).trans
      (add_le_add le_rfl (posterior_le hB _ _))) _
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    ((integrable_const t).sub hi) hj
  change (∫ u, t - g u ∂standard d)^2 ≤ _ at h
  rw [integral_sub (integrable_const t) hi, integral_const] at h
  simpa [predictor, g] using h

/-- A tight family of evaluations may live on different probability
spaces and need not converge. Only the posterior inputs must converge. -/
theorem eval_sq_tight {B : ℝ} (hB : 0 ≤ B) {p : ℕ → Param d} {q : Param d}
    (hp : Tendsto p atTop (𝓝 q))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Vec d) (hZ : ∀ n, Measurable (Z n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (Vec d), IsCompact K ∧
      ∀ᶠ n in atTop, (μ n).real (Z n ⁻¹' Kᶜ) ≤ ε) :
    Tendsto (fun n => ∫ x, (predictor B (p n) (Z n x) - predictor B q (Z n x))^2 ∂μ n)
      atTop (𝓝 0) := by
  have hc := predictor_cont (d := d) hB
  have hl : TendstoLocallyUniformly
      (fun n z => (predictor B (p n) z - predictor B q z)^2) (fun _ => 0) atTop := by
    have h := local_limit (f := fun a z => (predictor B a z - predictor B q z)^2)
      hp ((hc.sub (hc.comp ((continuous_const (y := q)).prodMk continuous_snd))).pow 2)
    simpa using h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := (B + B)^2 + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨K,hK,hsmall⟩ := ht (ε / 3 / C) (by positivity)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hl K hK
  filter_upwards [hsmall, Metric.tendstoUniformlyOn_iff.mp hu (ε/3) (by positivity)]
    with n hsmall hn
  let S := Z n ⁻¹' Kᶜ
  have hs : MeasurableSet S := hZ n hK.isClosed.measurableSet.compl
  have hi := (integrable_const (μ := μ n) C).indicator hs
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_const (ε/3)).add hi) (ae_of_all _ fun x => ?_)) ?_
  · simp only [Pi.add_apply]
    by_cases h : Z n x ∈ K
    · rw [indicator_of_notMem (show x ∉ S from not_not.mpr h) _, add_zero]
      simpa only [dist_zero_left] using (hn (Z n x) h).le
    · rw [indicator_of_mem (show x ∈ S from h) _, Real.norm_eq_abs, abs_pow]
      have hb := (abs_sub (predictor B (p n) (Z n x)) (predictor B q (Z n x))).trans
        (add_le_add (predictor_le hB _ _) (predictor_le hB _ _))
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by unfold C; linarith)
  · rw [integral_add' (integrable_const _) hi, integral_indicator hs,
      setIntegral_const, smul_eq_mul]
    have h1 : (∫ _ : Ω n, ε / 3 ∂μ n) = ε/3 := by simp
    have h2 : (μ n).real S * C ≤ ε / 3 := (le_div_iff₀ hC).mp hsmall
    linarith

/-- In the joint weak limit of the paper the required tightness is automatic. -/
theorem eval_sq {B : ℝ} (hB : 0 ≤ B) {p : ℕ → Param d} {q : Param d}
    (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => ∫ x, (predictor B (p n) x.2 - predictor B q x.2)^2
      ∂(p n).1.toMeasure) atTop (𝓝 0) := by
  refine eval_sq_tight hB hp (fun n => (p n).1.toMeasure)
    (fun _ => Prod.snd) (fun _ => measurable_snd) ?_
  intro ε he
  have hm : Tendsto (fun n => (p n).1.map Prod.snd) atTop (𝓝 (q.1.map Prod.snd)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun n => (p n).1) q.1
      ((continuous_fst.tendsto q).comp hp) continuous_snd
  obtain ⟨K,hK,hb⟩ := ProductTight.compact_of_tendsto hm (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr he)
  refine ⟨K,hK,Eventually.of_forall fun n => ?_⟩
  have h := hb n
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd
    hK.isClosed.measurableSet.compl] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal he.le)

/-- Integrating Jensen gives the same risk bound after removing the noise. -/
theorem denoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ} (hB : 0 ≤ B) (p : Param d) (Z : Ω → Vec d) (f : Ω → ℝ)
    (hi : Integrable (fun x => ∫ u, (f x - posterior B p (noisy p.2 (Z x) u))^2
      ∂standard d) μ) :
    (∫ x, (f x - predictor B p (Z x))^2 ∂μ) ≤
      ∫ x, ∫ u, (f x - posterior B p (noisy p.2 (Z x) u))^2 ∂standard d ∂μ :=
  integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    (ae_of_all _ fun x => denoise_sq hB p (Z x) (f x))

theorem risk_shift {t a b B ε : ℝ} (he : 0 < ε) (ht : |t| ≤ B) (ha : |a| ≤ B) :
    (t-b)^2 ≤ (t-a)^2 + ε + (1 + (B+B)^2/ε) * (a-b)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub t a).trans (add_le_add ht ha)) 2
  rw [sq_abs] at h
  have hm := mul_le_mul_of_nonneg_right h (sq_nonneg (a-b))
  field_simp
  nlinarith only [hm, sq_nonneg (ε - (t-a)*(a-b))]

/-- Abstract limsup step for Proposition 4.1. The input is the
noisy squared-error bound at fixed resolution (with C equal to C_F/k).
The target f can depend on the full set of pins. -/
theorem risk_limsup {B C : ℝ} (hB : 0 ≤ B) {p : ℕ → Param d} {q : Param d}
    (hp : Tendsto p atTop (𝓝 q))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Vec d) (hZ : ∀ n, Measurable (Z n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (Vec d), IsCompact K ∧
      ∀ᶠ n in atTop, (μ n).real (Z n ⁻¹' Kᶜ) ≤ ε)
    (f : ∀ n, Ω n → ℝ) (hf : ∀ n, ∀ᵐ x ∂μ n, |f n x| ≤ B)
    (hr : ∀ᶠ n in atTop,
      Integrable (fun x => ∫ u, (f n x - posterior B (p n)
        (noisy (p n).2 (Z n x) u))^2 ∂standard d) (μ n) ∧
      (∫ x, ∫ u, (f n x - posterior B (p n)
        (noisy (p n).2 (Z n x) u))^2 ∂standard d ∂μ n) ≤ C) :
    limsup (fun n => ∫ x, (f n x - predictor B q (Z n x))^2 ∂μ n) atTop ≤ C := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  let M := 1 + (B+B)^2/(ε/2)
  have hl := (eval_sq_tight hB hp μ Z hZ ht).const_mul M
  rw [mul_zero] at hl
  have hlo : ∀ᶠ n in atTop, 0 ≤ ∫ x, (f n x - predictor B q (Z n x))^2 ∂μ n :=
    Eventually.of_forall fun n => integral_nonneg fun x => sq_nonneg _
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge hlo).isCoboundedUnder_le
  filter_upwards [hr, hl.eventually_lt_const (half_pos he)] with n hn hsmall
  have hm (a : Param d) : Measurable (fun x => predictor B a (Z n x)) :=
    ((predictor_cont hB).comp ((continuous_const (y := a)).prodMk continuous_id)).measurable.comp
      (hZ n)
  have hi : Integrable (fun x => (predictor B (p n) (Z n x) - predictor B q (Z n x))^2)
      (μ n) := by
    refine Integrable.of_bound (by have ha := hm (p n); have hb := hm q; fun_prop)
      ((B+B)^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (predictor_le hB _ _) (predictor_le hB _ _))) 2
  have hj := hn.1.add (integrable_const (ε/2))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hj.add (hi.const_mul M)) ?_).trans ?_
  · filter_upwards [hf n] with x hx
    exact (risk_shift (b := predictor B q (Z n x)) (half_pos he) hx
      (predictor_le hB (p n) (Z n x))).trans (add_le_add
        (add_le_add (denoise_sq hB (p n) (Z n x) (f n x)) le_rfl) le_rfl)
  · rw [integral_add' hj (hi.const_mul M), integral_add' hn.1 (integrable_const _),
      integral_const_mul]
    have heq : (∫ _ : Ω n, ε / 2 ∂μ n) = ε/2 := by simp
    linarith only [heq, hn.2, hsmall]

/-- The fixed-resolution limits together. The two components of each parameter
are the law of (F,Z) and the vector of precisions k times the patch masses.
For bounded F, `posterior_eq` removes the clipping on every such law. -/
theorem limits {B : ℝ} (hB : 0 ≤ B) {μ : ℕ → Law d} {ν : Law d}
    (hμ : Tendsto μ atTop (𝓝 ν)) {w : ℕ → Weight d} {v : Weight d}
    (hw : ∀ i, Tendsto (fun n => (w n).val i) atTop (𝓝 (v.val i))) :
    TendstoLocallyUniformly (fun n => numer B (μ n, w n)) (numer B (ν, v)) atTop ∧
    TendstoLocallyUniformly (fun n => denom (μ n, w n)) (denom (ν, v)) atTop ∧
    TendstoLocallyUniformly (fun n => posterior B (μ n, w n)) (posterior B (ν, v)) atTop ∧
    TendstoLocallyUniformly (fun n => predictor B (μ n, w n)) (predictor B (ν, v)) atTop ∧
    Tendsto (fun n => ∫ x, (predictor B (μ n, w n) x.2 - predictor B (ν, v) x.2)^2
      ∂(μ n).toMeasure) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (μ n, w n)) atTop (𝓝 (ν, v)) :=
    hμ.prodMk_nhds (show Tendsto w atTop (𝓝 v) from
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr hw))
  exact ⟨local_limit (f := numer B) hp (numer_cont hB),
    local_limit (f := denom) hp denom_cont,
    local_limit (f := posterior B) hp (posterior_cont hB),
    predictor_limit hB hμ hw, eval_sq hB hp⟩

end QuarticField.Denoise
end
