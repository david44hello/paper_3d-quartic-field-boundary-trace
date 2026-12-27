-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NoisyRisk

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace QuarticField.ProjectionLoss

section Projection
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {Z : Ω → E} {p h : E → ℝ}

theorem tested_of_condExp (hz : Measurable Z) (hf : Integrable F μ)
    (hp : (fun x => p (Z x)) =ᵐ[μ] μ[F | MeasurableSpace.comap Z inferInstance]) :
    Tested μ F Z p := by
  rintro g mg ⟨M, bg⟩
  let H := fun x => g (Z x)
  have hm := measurable_iff_comap_le.mp hz
  have hZ : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
    Measurable.of_comap_le le_rfl
  have hH : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] H :=
    (mg.comp hZ).stronglyMeasurable
  have hi : Integrable (F * H) μ := hf.mul_bdd (hH.mono hm).aestronglyMeasurable
    (c := M) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bg _)
  have ht : μ[F * H | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      μ[F | MeasurableSpace.comap Z inferInstance] * H :=
    condExp_mul_of_stronglyMeasurable_right hH hi hf
  have he : (fun x => p (Z x)) * H =ᵐ[μ] μ[F * H | MeasurableSpace.comap Z inferInstance] :=
    (hp.mul EventuallyEq.rfl).trans ht.symm
  exact ((integral_congr_ae he).trans (integral_condExp hm)).symm

private theorem unit_memLp {f : Ω → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact bf x)

/-- An exact orthogonal decomposition against each measurable unit competitor
on the same observation. Both errors are integrable. -/
theorem Tested.split (hp : Tested μ F Z p) (hz : Measurable Z) (hf : MemLp F 2 μ)
    (mp : Measurable p) (bp : ∀ z, |p z| ≤ 1)
    (mh : Measurable h) (bh : ∀ z, |h z| ≤ 1) :
    Integrable (fun x => (F x - p (Z x)) ^ 2) μ ∧
    Integrable (fun x => (p (Z x) - h (Z x)) ^ 2) μ ∧
    (∫ x, (F x - h (Z x)) ^ 2 ∂μ) =
      (∫ x, (F x - p (Z x)) ^ 2 ∂μ) + ∫ x, (p (Z x) - h (Z x)) ^ 2 ∂μ := by
  have ip : MemLp (fun x => p (Z x)) 2 μ :=
    unit_memLp (mp.comp hz) (fun _ => bp _)
  have ih : MemLp (fun x => h (Z x)) 2 μ :=
    unit_memLp (mh.comp hz) (fun _ => bh _)
  have orth := hp (fun z => p z - h z) (mp.sub mh)
    ⟨1 + 1, fun z => (abs_sub _ _).trans (add_le_add (bp z) (bh z))⟩
  have zero : (∫ x, (F x - p (Z x)) * (p (Z x) - h (Z x)) ∂μ) = 0 := by
    simp_rw [sub_mul]
    exact (integral_sub (hf.integrable_mul (ip.sub ih))
      (ip.integrable_mul (ip.sub ih))).trans (sub_eq_zero.mpr orth)
  have i₁ : Integrable (fun x => (F x - p (Z x)) ^ 2) μ := (hf.sub ip).integrable_sq
  have i₂ : Integrable (fun x => (p (Z x) - h (Z x)) ^ 2) μ := (ip.sub ih).integrable_sq
  have i₃ : Integrable (fun x => (F x - p (Z x)) * (p (Z x) - h (Z x))) μ :=
    (hf.sub ip).integrable_mul (ip.sub ih)
  refine ⟨i₁, i₂, ?_⟩
  rw [← integral_add i₁ i₂]
  have isum : Integrable (fun x => (F x - p (Z x)) ^ 2 + (p (Z x) - h (Z x)) ^ 2) μ :=
    i₁.add i₂
  calc
    _ = ∫ x, ((F x - p (Z x)) ^ 2 + (p (Z x) - h (Z x)) ^ 2) +
        2 * ((F x - p (Z x)) * (p (Z x) - h (Z x))) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      ring
    _ = _ := by rw [integral_add isum (i₃.const_mul 2), integral_const_mul, zero, mul_zero, add_zero]

end Projection

open Denoise PinGradient NoisyResponse SoftHessian Surface LatticeGibbs.Quartic
open FibreVariance (weights rows)

variable {I : Type} [Fintype I] {m : I → ℝ} {r q : ℕ} (σ : Fin r ≃ Fixed m)
  {J : I → I → ℝ} {h R : I → ℝ} {L k a d A C : ℝ} {b : Fin q → Fixed m → ℝ}
  {F : (I → ℝ) → ℝ} {α : Vec r → EuclideanSpace ℝ (Fin q)}
  {t : EuclideanSpace ℝ (Fin q) → Vec q} {p : EuclideanSpace ℝ (Fin q) → ℝ}

/-- On the original full-pin experiment the fibre competitor is a function
of the observed coordinates as soon as they decode the weighted rows. -/
theorem risk_tested (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val)
    (mα : Measurable α) (mt : Measurable t)
    (decode : ∀ y, Posterior.project (weights σ) (rows σ b) y = t (α y))
    (mp : Measurable p) (bp : ∀ z, |p z| ≤ 1)
    (hp : Tested ((gibbsMeasure J h R (fun _ => L)).prod (standard r)) (fun x => F x.1)
      (fun x => α (Posterior.observation w (readPins σ) x)) p) :
    let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
    let Y := Posterior.observation w (readPins σ)
    Integrable (fun x => (F x.1 - p (α (Y x))) ^ 2) μ ∧
    (∫ x, (F x.1 - p (α (Y x))) ^ 2 ∂μ) ≤
      2 * square m (fun _ => C) / k + square m (fun _ => 2*C) / (d*a*k/8) := by
  intro μ Y
  have := isProbabilityMeasure_gibbsMeasure J h R (fun _ => L) (fun _ => hl)
  obtain ⟨g, mg, bg, err⟩ :=
    FibreVariance.competitor σ bl spin hl sym nn hk hm ha hd hc hr large cover est hf hb w hw
  have hz : Measurable (fun x => α (Y x)) :=
    mα.comp (Posterior.observation_meas w (readPins_continuous σ).measurable)
  have hi : MemLp (fun x => F x.1) 2 μ :=
    unit_memLp (hf.comp measurable_fst) (fun _ => hb _)
  obtain ⟨int, _, eq⟩ := hp.split hz hi mp bp (mg.comp mt) (fun z => bg (t z))
  refine ⟨int, ?_⟩
  calc
    _ ≤ ∫ x, (F x.1 - (g ∘ t) (α (Y x))) ^ 2 ∂μ :=
      (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq eq.symm
    _ = ∫ x, (F x.1 - g (Posterior.project (weights σ) (rows σ b) (Y x))) ^ 2 ∂μ := by
      simp only [Function.comp_apply, decode]
    _ ≤ _ := err

/-- The same bound for any version of the conditional mean given the
Euclidean observation. There is no requirement of injectivity on α. -/
theorem risk_condExp (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val)
    (mα : Measurable α) (mt : Measurable t)
    (decode : ∀ y, Posterior.project (weights σ) (rows σ b) y = t (α y))
    (mp : Measurable p) (bp : ∀ z, |p z| ≤ 1)
    (hp : let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
      let Z := fun x => α (Posterior.observation w (readPins σ) x)
      (fun x => p (Z x)) =ᵐ[μ] μ[fun x => F x.1 | MeasurableSpace.comap Z inferInstance]) :
    let μ := (gibbsMeasure J h R (fun _ => L)).prod (standard r)
    let Y := Posterior.observation w (readPins σ)
    Integrable (fun x => (F x.1 - p (α (Y x))) ^ 2) μ ∧
    (∫ x, (F x.1 - p (α (Y x))) ^ 2 ∂μ) ≤
      2 * square m (fun _ => C) / k + square m (fun _ => 2*C) / (d*a*k/8) := by
  have := isProbabilityMeasure_gibbsMeasure J h R (fun _ => L) (fun _ => hl)
  refine risk_tested σ bl spin hl sym nn hk hm ha hd hc hr large cover est hf hb w hw
    mα mt decode mp bp ?_
  refine tested_of_condExp (mα.comp (Posterior.observation_meas w
    (readPins_continuous σ).measurable)) ?_ hp
  exact Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)

/-- Probability-law form, using the original site-noise weights and the
same probability measure on spin configurations as the input experiment. -/
theorem risk (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hm : ∀ i, 0 ≤ m i) (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ C)
    (hr : ∀ i, m i ≠ 0 → row m (penalized J R L m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (penalized J R L m k) k a d b)
    (est : Bounds J h R L m k F C) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1)
    (w : Weight r) (hw : ∀ i, w.val i = k * m (σ i).val)
    (mα : Measurable α) (mt : Measurable t)
    (decode : ∀ y, Posterior.project (weights σ) (rows σ b) y = t (α y))
    (mp : Measurable p) (bp : ∀ z, |p z| ≤ 1)
    {P : ProbabilityMeasure (I → ℝ)} (law : P.toMeasure = gibbsMeasure J h R (fun _ => L))
    (hp : let μ := P.toMeasure.prod (standard r)
      let Z := fun x => α (Posterior.observation w (readPins σ) x)
      (fun x => p (Z x)) =ᵐ[μ] μ[fun x => F x.1 | MeasurableSpace.comap Z inferInstance]) :
    let μ := P.toMeasure.prod (standard r)
    let Y := Posterior.observation w (readPins σ)
    Integrable (fun x => (F x.1 - p (α (Y x))) ^ 2) μ ∧
    (∫ x, (F x.1 - p (α (Y x))) ^ 2 ∂μ) ≤
      2 * square m (fun _ => C) / k + square m (fun _ => 2*C) / (d*a*k/8) := by
  rw [law] at hp ⊢
  exact risk_condExp σ bl spin hl sym nn hk hm ha hd hc hr large cover est hf hb w hw
    mα mt decode mp bp hp

end QuarticField.ProjectionLoss
end
