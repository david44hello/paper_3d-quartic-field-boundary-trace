-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Association

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Association
open LatticeGibbs.Quartic
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] [Preorder X]

def Related (μ ν : Measure X) : Prop :=
  ∀ f g : X → ℝ≥0∞, Measurable f → Measurable g → Monotone f → Monotone g →
    (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂ν) ≤ μ Set.univ * ∫⁻ x, f x * g x ∂ν

theorem Related.scale {μ ν : Measure X} (h : Related μ ν) (a b : ℝ≥0∞) :
    Related (a • μ) (b • ν) := by
  intro f g hf hg mf mg
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_apply, lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm a (μ Set.univ)]
  exact mul_le_mul' le_rfl (h f g hf hg mf mg)

variable {I : Type} [Fintype I]

theorem from_density {a b : (I → ℝ) → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (h : Four.Ordered a b a b) :
    Related (volume.withDensity a) (volume.withDensity b) := by
  intro f g hf hg mf mg
  rw [lintegral_withDensity_eq_lintegral_mul _ ha hf, lintegral_withDensity_eq_lintegral_mul _ hb hg,
    lintegral_withDensity_eq_lintegral_mul _ hb (show Measurable (fun x => f x * g x) from hf.mul hg),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, volume_pi]
  exact Four.product (fun _ => volume) (ha.mul hf) (hb.mul hg) ha (hb.mul (hf.mul hg))
    (order_mul h mf mg)

theorem restricted {J : I → I → ℝ} {h g r l : I → ℝ} {S : Set (I → ℝ)}
    (hn : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (hh : h ≤ g)
    (hs : MeasurableSet S) (st : Stable S) :
    Related ((gibbsMeasure J h r l).restrict S) ((gibbsMeasure J g r l).restrict S) := by
  have hm (u : I → ℝ) : Measurable (D J u r l) := measurable_density _ _ _ _
  have ht := from_density ((hm h).indicator hs) ((hm g).indicator hs)
    (restrict_order (density_order hn hl hh) st)
  rw [withDensity_indicator hs, withDensity_indicator hs, ← restrict_withDensity hs,
    ← restrict_withDensity hs] at ht
  exact ht

theorem uncut {J : I → I → ℝ} {h g r l : I → ℝ} (hn : ∀ i j, 0 ≤ J i j)
    (hl : ∀ i, 0 < l i) (hh : h ≤ g) :
    Related (gibbsMeasure J h r l) (gibbsMeasure J g r l) := by
  simpa only [Measure.restrict_univ] using
    restricted (r := r) hn hl hh MeasurableSet.univ stable_full

variable {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem Related.positive (h : Related μ ν)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : Monotone f) (mg : Monotone g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => f x * g x) ν) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂ν) ≤ ∫ x, f x * g x ∂ν := by
  let F := fun x => ENNReal.ofReal (f x)
  let G := fun x => ENNReal.ofReal (g x)
  have hm : Monotone F := fun _ _ hxy => ENNReal.ofReal_le_ofReal (mf hxy)
  have hn : Monotone G := fun _ _ hxy => ENNReal.ofReal_le_ofReal (mg hxy)
  have hw : 0 ≤ᵐ[ν] fun x => f x * g x := ae_of_all _ fun x => mul_nonneg (nf x) (ng x)
  have ht := h F G hf.ennreal_ofReal hg.ennreal_ofReal hm hn
  have he (x : X) : F x * G x = ENNReal.ofReal (f x*g x) := (ENNReal.ofReal_mul (nf x)).symm
  simp only [measure_univ, one_mul, he, ← ofReal_integral_eq_lintegral_ofReal hi hw] at ht
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg_of_ae hw)] at hp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nf) hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ ng) hg.aestronglyMeasurable]
  exact hp

theorem Related.shift_monotone (h : Related μ ν)
    {f : X → ℝ} (hf : Measurable f) (mf : Monotone f)
    (hi : Integrable f μ) (hj : Integrable f ν) {B : ℝ} (hb : ∀ x, -B ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have ht := h.positive (f := fun x => f x + B) (g := fun _ => (1:ℝ))
    (hf.add measurable_const) measurable_const (fun _ _ hxy => by linarith [mf hxy])
    monotone_const (fun x => by linarith [hb x]) (fun _ => zero_le_one)
    (by simp only [mul_one]; exact hj.add (integrable_const B))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at ht
  rw [integral_add hi (integrable_const B), integral_add hj (integrable_const B)] at ht
  simpa only [integral_const, probReal_univ, one_smul, add_le_add_iff_right] using ht

omit [IsProbabilityMeasure ν] in
theorem Related.shift_fkg (h : Related μ μ) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (mf : Monotone f) (mg : Monotone g)
    (hi : Integrable f μ) (hj : Integrable g μ) (hp : Integrable (fun x => f x*g x) μ)
    {A B : ℝ} (ha : ∀ x, -A ≤ f x) (hb : ∀ x, -B ≤ g x) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hex : (fun x => (f x + A)*(g x + B)) =
      fun x => f x*g x + B*f x + A*g x + A*B := by funext x; ring
  have h1 : Integrable (fun x => f x*g x + B*f x) μ := hp.add (hi.const_mul B)
  have h2 : Integrable (fun x => f x*g x + B*f x + A*g x) μ := h1.add (hj.const_mul A)
  have ht := h.positive (f := fun x => f x + A) (g := fun x => g x + B)
    (hf.add measurable_const) (hg.add measurable_const)
    (fun _ _ hxy => add_le_add (mf hxy) le_rfl) (fun _ _ hxy => add_le_add (mg hxy) le_rfl)
    (fun x => by linarith [ha x]) (fun x => by linarith [hb x])
    (by rw [hex]; exact h2.add (integrable_const (A*B)))
  rw [hex, integral_add h2 (integrable_const _), integral_add h1 (hj.const_mul _),
    integral_add hp (hi.const_mul _), integral_add hi (integrable_const _),
    integral_add hj (integrable_const _)] at ht
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at ht
  linarith only [ht]

def trim (n : ℕ) (x : ℝ) := max x (-(n:ℝ))

theorem trim_norm (n : ℕ) (x : ℝ) : ‖trim n x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨(neg_abs_le x).trans (le_max_left _ _),
    max_le (le_abs_self _) ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg _))⟩

theorem trim_limit (x : ℝ) : Tendsto (fun n => trim n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-x))] with n hn
  exact (max_eq_left (by linarith : -(n:ℝ) ≤ x)).symm

omit [Preorder X] [IsProbabilityMeasure μ] in
theorem trim_integrable {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) (n : ℕ) :
    Integrable (fun x => trim n (f x)) μ :=
  hi.norm.mono' (hf.max measurable_const).aestronglyMeasurable (ae_of_all _ (fun x => trim_norm n (f x)))

omit [Preorder X] [IsProbabilityMeasure μ] in
theorem trim_int {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Tendsto (fun n => ∫ x, trim n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (trim_integrable hf hi n).aestronglyMeasurable) hi.norm
    (fun n => ae_of_all _ fun x => trim_norm n (f x)) (ae_of_all _ fun x => trim_limit (f x))

/-- Stochastic order for signed increasing functions under a change of pins. -/
theorem Related.monotone (h : Related μ ν) {f : X → ℝ} (hf : Measurable f) (mf : Monotone f)
    (hi : Integrable f μ) (hj : Integrable f ν) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  refine le_of_tendsto_of_tendsto' (trim_int hf hi) (trim_int hf hj) fun n => ?_
  exact h.shift_monotone (hf.max measurable_const) (mf.max monotone_const)
    (trim_integrable hf hi n) (trim_integrable hf hj n) (B := n) (fun x => le_max_right _ _)

/-- Association for signed increasing functions. Integrability, rather
than an a priori uniform bound, suffices. -/
theorem Related.fkg (h : Related μ μ) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (mf : Monotone f) (mg : Monotone g)
    (hi : Integrable f μ) (hj : Integrable g μ) (hp : Integrable (fun x => f x*g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  let F := fun n x => trim n (f x) * trim n (g x)
  have hb (n : ℕ) (x : X) : ‖F n x‖ ≤ ‖f x*g x‖ := by
    unfold F
    rw [norm_mul, norm_mul]
    exact mul_le_mul (trim_norm _ _) (trim_norm _ _) (norm_nonneg _) (norm_nonneg _)
  have hm (n : ℕ) : Measurable (F n) :=
    (hf.max measurable_const).mul (hg.max measurable_const)
  have hz : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x*g x‖)
      (fun n => (hm n).aestronglyMeasurable) hp.norm
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ fun x => (trim_limit _).mul (trim_limit _))
  refine le_of_tendsto_of_tendsto' ((trim_int hf hi).mul (trim_int hg hj)) hz fun n => ?_
  exact h.shift_fkg (hf.max measurable_const) (hg.max measurable_const)
    (mf.max monotone_const) (mg.max monotone_const) (trim_integrable hf hi n)
    (trim_integrable hg hj n) (hp.norm.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n)))
    (A := n) (B := n) (fun x => le_max_right _ _) (fun x => le_max_right _ _)

end Association

end QuarticField
end
