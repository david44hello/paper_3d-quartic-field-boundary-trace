-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridTrace
public import QuarticField.ScreenTorus
public import QuarticField.NoisyResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.LayerIdentity
open GridSurface PinGradient Split
open Prediction (core Supported)
open Critical (wrap)

variable {n s d : ℕ} {D : Domain} {f : Fin d → Test} {F : Field → ℝ}

/-! ## Restriction of the cylinder to the free sites -/

/-- The same physical sampling weights, with the columns at fixed sites omitted. -/
def weights (m : Torus n s → ℝ) (f : Fin d → Test)
    (i : Fin d) (j : Free m) := Infrared.sampleWeights s (f i) n j.val

def freeRamp (m : Torus n s → ℝ) (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ)
    (x : Free m → ℝ) : ℝ :=
  Ramp.product a k Finset.univ (BoundaryCost.smear (weights m f) x)

theorem freeRamp_bound (m : Torus n s → ℝ) (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ)
    (x : Free m → ℝ) : |freeRamp m f a k x| ≤ 1 := by
  have h := Ramp.bounds a k Finset.univ (BoundaryCost.smear (weights m f) x)
  exact (abs_of_nonneg h.1).le.trans h.2

private theorem test_bound (f : Fin d → Test) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, |f i x| ≤ M := by
  choose B hB using fun i => (f i).hasCompactSupport.exists_bound_of_continuous (f i).continuous
  have h0 (i) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => h0 i), fun i x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB i x).trans (Finset.single_le_sum (f := B) (fun j _ => h0 j) (Finset.mem_univ i))

/-- One Lipschitz coefficient works for all meshes, sides, and choices of the pins. -/
theorem freeRamp_lip (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n s : ℕ) (m : Torus n s → ℝ),
      CoordLip (freeRamp m f a k) (fun _ => C * mesh n ^ 3) := by
  obtain ⟨M, hM, hb⟩ := test_bound f
  obtain ⟨L, hL⟩ := Ramp.lipschitz a k Finset.univ
  refine ⟨(L : ℝ) * M, by positivity, fun n s m => ?_⟩
  have ha := pow_pos (mesh_pos n) 3
  have hw (i : Fin d) (j : Free m) : |weights m f i j| ≤ M * mesh n ^ 3 := by
    rw [weights, Infrared.sampleWeights, abs_mul, abs_of_pos ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ _) ha.le
  have h := cylinder_lip (Ramp.smooth a k Finset.univ)
    (L := (L : ℝ)) (fun _ => norm_fderiv_le_of_lipschitz ℝ hL)
    (a := fun _ => M * mesh n ^ 3) (fun _ => mul_nonneg hM ha.le) hw
  intro x i t
  simpa only [freeRamp, mul_assoc] using h x i t

theorem freeRamp_eq (hs : closure D.val ⊆ chart s) (hf : ∀ i, Orthants.Positive D.val (f i))
    (a : Fin d → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ φ : Torus n s → ℝ,
      Ramp.cylinder f a k (torusField n s φ) =
        freeRamp (masses (frontier D.val) s n) f a k
          (left (fun i => masses (frontier D.val) s n i = 0) φ) := by
  have hsamp (i : Fin d) := Infrared.sample_evaluates D.property.2.isCompact_closure hs
    (f i) (fun _ hx => subset_closure ((hf i).1 hx))
  filter_upwards [eventually_all.mpr hsamp,
    eventually_all.mpr (fun i => Prediction.inside_test (D := D) (hf i).1)] with n hn hin
  intro φ
  refine congrArg (Ramp.product a k Finset.univ) (funext fun i => ?_)
  rw [hn i φ, Infrared.smear, ← Fintype.sum_subtype_add_sum_subtype
    (fun j => masses (frontier D.val) s n j = 0)]
  have hz (j : Fixed (masses (frontier D.val) s n)) :
      Infrared.sampleWeights s (f i) n j.val * φ j.val = 0 := by
    have h0 : f i (Infrared.position n s j.val) = 0 := by
      by_contra h
      have hcore := hin i (Critical.coord j.val) h
      exact j.property (masses_inactive (Prediction.mem_core.mp hcore).2)
    rw [Infrared.sampleWeights, h0, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (s := Finset.univ) (fun j _ => hz j), add_zero]
  rfl

/-! ## Two descriptions of the conditional mean -/

private theorem unique_mean {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Y} (hz : Measurable z)
    {P Q : Y → ℝ} (hp : Measurable P) (hq : Measurable Q)
    (bp : ∀ y, |P y| ≤ 1) (bq : ∀ y, |Q y| ≤ 1)
    (test : ∀ H : Y → ℝ, Measurable H → (∀ y, |H y| ≤ 2) →
      (∫ x, P (z x) * H (z x) ∂μ) = ∫ x, Q (z x) * H (z x) ∂μ) :
    P ∘ z =ᵐ[μ] Q ∘ z := by
  let H := fun y => P y - Q y
  have hm : Measurable H := hp.sub hq
  have hb (y) : |H y| ≤ 2 := (abs_sub _ _).trans (by linarith [bp y, bq y])
  have hi (U : Y → ℝ) (hu : Measurable U) (bu : ∀ y, |U y| ≤ 1) :
      Integrable (fun x => U (z x) * H (z x)) μ := by
    refine Integrable.of_bound ((hu.comp hz).mul (hm.comp hz)).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bu _)).trans (hb _)
  have he := test H hm hb
  have hzero : (∫ x, P (z x) * H (z x) - Q (z x) * H (z x) ∂μ) = 0 := by
    rw [integral_sub (hi P hp bp) (hi Q hq bq), he, sub_self]
  have nn (x : Ω) : 0 ≤ P (z x) * H (z x) - Q (z x) * H (z x) := by
    rw [← sub_mul]
    exact mul_self_nonneg (H (z x))
  have haz := (integral_eq_zero_iff_of_nonneg nn ((hi P hp bp).sub (hi Q hq bq))).mp hzero
  filter_upwards [haz] with x hx
  change P (z x) * H (z x) - Q (z x) * H (z x) = 0 at hx
  rw [← sub_mul] at hx
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)

variable {m : Torus n s → ℝ}

/-- The block pin values are actual layer coordinates, by exact recovery
of a single spin from the periodic field. -/
theorem reads_pins (p : Parameters) (D : Domain) (F : Field → ℝ)
    (hpin : ∀ j ∈ exteriorSites (core D n), m (wrap n s j) ≠ 0)
    (φ ψ : Torus n s → ℝ)
    (he : right (fun i => m i = 0) φ = right (fun i => m i = 0) ψ) :
    Prediction.layer p D F n (torusField n s φ) =
      Prediction.layer p D F n (torusField n s ψ) := by
  have eq : Prediction.pins n (core D n) (torusField n s φ) =
      Prediction.pins n (core D n) (torusField n s ψ) := by
    funext j
    rw [Prediction.pins, Prediction.pins, CommonTrace.one_site, CommonTrace.one_site]
    exact congrFun he ⟨_, hpin j.val j.property⟩
  unfold Prediction.layer Prediction.mean
  rw [eq]

/-- Resampling the core preserves pairing with any bounded measurable
function of the pinned sites, since every pin is outside the core. -/
theorem core_conditional (p : Parameters) {z : Site} (fit : MovedChart.Fits n s (core D n) z)
    (hf : Prediction.unit F) (supp : Supported n (core D n) F)
    (hfree : ∀ j ∈ core D n, m (wrap n s j) = 0)
    {H : (Fixed m → ℝ) → ℝ} {K : ℝ} (hH : Measurable H) (bH : ∀ y, |H y| ≤ K) :
    (∫ φ, F (torusField n s φ) * H (right (fun i => m i = 0) φ) ∂(periodic p n s).toMeasure) =
      ∫ φ, Prediction.layer p D F n (torusField n s φ) * H (right (fun i => m i = 0) φ)
        ∂(periodic p n s).toMeasure := by
  let c := MovedChart.chart fit p
  have outside (i : Fixed m) : ¬ c.A i.val := by
    intro hi
    have he := hfree (MovedChart.lift z i.val) hi
    rw [MovedChart.back] at he
    exact i.property he
  let readPins := fun (y : Out c.A → ℝ) (i : Fixed m) => y ⟨i.val, outside i⟩
  have hread : Measurable readPins := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i.val, outside i⟩ : Out c.A)
  let W := fun x => F (boxField n (core D n) x)
  have hw : Measurable (W ∘ c.read) :=
    (hf.1.comp (measurable_boxField _ _)).comp c.measurable
  have eq := block_conditional c.A (interaction n adj) (Laplace.constant n s p.field)
    (Buffered.quad p n (Torus n s)) (Buffered.quartic p n (Torus n s))
    (Cut.bonds_symm n) (Buffered.qpos p n) hw (M := 1) (fun _ => hf.norm _)
    (hH.comp hread) (B := K) (fun _ => bH _)
  have hμ : (periodic p n s).toMeasure = LatticeGibbs.Quartic.gibbsMeasure (interaction n adj)
      (Laplace.constant n s p.field) (Buffered.quad p n (Torus n s))
      (Buffered.quartic p n (Torus n s)) := Laplace.periodic_eq p n s p.field
  rw [hμ]
  refine Eq.trans ?_ (eq.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    exact congrArg (· * H (right (fun i => m i = 0) φ)) (Prediction.torus_inside p fit supp φ)
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    have pin : Prediction.pins n (core D n) (torusField n s φ) = c.pin (right c.A φ) :=
      funext fun j => CommonTrace.one_site j.val φ
    have hmean : (∫ x, W x ∂(pinned p n (core D n) (c.pin (right c.A φ))).toMeasure) =
        Prediction.layer p D F n (torusField n s φ) := by
      simp only [Prediction.layer, Prediction.mean, pin, W]
    exact congrArg (· * H (right (fun i => m i = 0) φ))
      ((Prediction.uncut_kernel c W (right c.A φ)).trans hmean)

/-- Compare the two bounded conditional means using their difference
as a pin test. The identification is under the original periodic law. -/
theorem agreement (p : Parameters) {z : Site} (fit : MovedChart.Fits n s (core D n) z)
    (hf : Prediction.unit F) (supp : Supported n (core D n) F)
    (hfree : ∀ j ∈ core D n, m (wrap n s j) = 0)
    (hpin : ∀ j ∈ exteriorSites (core D n), m (wrap n s j) ≠ 0)
    {G : (Free m → ℝ) → ℝ} (hg : Measurable G) (bg : ∀ x, |G x| ≤ 1)
    (he : ∀ φ, F (torusField n s φ) = G (left (fun i => m i = 0) φ)) :
    Prediction.layer p D F n ∘ torusField n s =ᵐ[(periodic p n s).toMeasure]
      NoisyResponse.onLayer m (layerMean p m (fun _ => mesh n ^ 3 * p.field) G) := by
  let A := fun i => m i = 0
  let fill := fun y : Fixed m → ℝ => Split.join A 0 y
  have hfill : Measurable fill :=
    (Split.split A).symm.measurable.comp (measurable_const.prodMk measurable_id)
  let P := fun y => Prediction.layer p D F n (torusField n s (fill y))
  let h := fun _ : Torus n s => mesh n ^ 3 * p.field
  let Q := layerMean p m h G
  have hu : Prediction.unit (Prediction.layer p D F n) := Prediction.mean_unit _ _ _ hf
  have hp : Measurable P := (hu.1.comp (measurable_torusField _ _)).comp hfill
  have hq : Measurable Q := layer_measurable p h hg
  have hpφ (φ) : P (right A φ) = Prediction.layer p D F n (torusField n s φ) :=
    reads_pins p D F hpin _ _ (projections A 0 (right A φ)).2
  have heq : P ∘ right A =ᵐ[(periodic p n s).toMeasure] Q ∘ right A := by
    refine unique_mean _ (right_measurable A) hp hq (fun _ => hu.norm _)
      (layer_bounded p h bg) ?_
    intro H hH bH
    have hcore := core_conditional p fit hf supp hfree hH bH
    have hfull := periodic_conditional p hg bg hH bH
    simp_rw [hpφ]
    refine hcore.symm.trans (Eq.trans ?_ hfull)
    exact integral_congr_ae (ae_of_all _ fun φ =>
      congrArg (· * H (right A φ)) (he φ))
  filter_upwards [heq] with φ hφ
  exact (hpφ φ).symm.trans hφ

/-- An interior ramp factors through the free spins with uniform per-site
cost of order the cell volume. Its screened predictor is the conditional
mean given all nonzero-mass sites of the torus. -/
theorem ramp (p : Parameters) (D : Domain) (hs : closure D.val ⊆ chart s)
    (hf : ∀ i, Orthants.Positive D.val (f i)) (a : Fin d → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let m := masses (frontier D.val) s n
      ∃ G : (Free m → ℝ) → ℝ, Measurable G ∧ (∀ x, |G x| ≤ 1) ∧
        CoordLip G (fun _ => C * mesh n ^ 3) ∧
        (∀ φ, Ramp.cylinder f a k (torusField n s φ) = G (left (fun i => m i = 0) φ)) ∧
        Prediction.layer p D (Ramp.cylinder f a k) n ∘ torusField n s =ᵐ[(periodic p n s).toMeasure]
          NoisyResponse.onLayer m (layerMean p m (fun _ => mesh n ^ 3 * p.field) G) := by
  obtain ⟨C, hC, lip⟩ := freeRamp_lip f a k
  have hchart : frontier D.val ⊆ chart s := frontier_subset_closure.trans hs
  obtain ⟨c, _, hc, _, hlo⟩ := masses_bounds D.property hchart
  have hu : Prediction.unit (Ramp.cylinder f a k) := (ExteriorTests.Test01.ramp hf a k).basic
  refine ⟨C, hC, ?_⟩
  filter_upwards [freeRamp_eq hs hf a k, Prediction.interior_ramp hf a k,
    Prediction.core_torus (D := D) (s := s) ⟨0, hs⟩, hlo] with n he supp hfit hn
  obtain ⟨z, fit⟩ := hfit
  let m := masses (frontier D.val) s n
  have hfree (j) (hj : j ∈ core D n) : m (wrap n s j) = 0 := by
    obtain ⟨hd, hoff⟩ := Prediction.mem_core.mp hj
    apply masses_inactive
    rw [mem_active_iff, Infrared.position_wrap (hs (subset_closure hd))]
    exact hoff
  have hpin (j) (hj : j ∈ exteriorSites (core D n)) : m (wrap n s j) ≠ 0 := by
    obtain ⟨hd, hon⟩ := Prediction.pin_layer hj
    have ha : wrap n s j ∈ active n s (frontier D.val) := by
      rw [mem_active_iff, Infrared.position_wrap (hs (subset_closure hd))]
      exact hon
    exact ((mul_pos hc (pow_pos (mesh_pos n) 2)).trans_le (hn _ ha).1).ne'
  have hg := (lip n s m).continuous.measurable
  have bg := freeRamp_bound m f a k
  exact ⟨freeRamp m f a k, hg, bg, lip n s m, he,
    agreement p fit hu supp hfree hpin hg bg he⟩

end QuarticField.LayerIdentity
end
