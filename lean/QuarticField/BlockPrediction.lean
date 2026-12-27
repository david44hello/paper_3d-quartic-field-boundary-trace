-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CommonPrediction
public import QuarticField.MovedChart
public import QuarticField.MixtureField

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace Prediction
open BlockChart Split Buffered RecoverSpin ExteriorTests

variable {I : Type} [Fintype I] {p : Parameters} {n s : ℕ} {B : Finset Site}
  {J : I → I → ℝ} {h : I → ℝ} {F H : Field → ℝ} {W : Set Space}

def pins (n : ℕ) (B : Finset Site) (X : Field) : Pins B :=
  fun j => X (spinTest n j.val) / mesh n ^ 3

def mean (p : Parameters) (n : ℕ) (B : Finset Site) (F : Field → ℝ) (X : Field) :=
  ∫ x, F (boxField n B x) ∂(pinned p n B (pins n B X)).toMeasure

theorem mean_unit (p : Parameters) (n : ℕ) (B : Finset Site) (hf : unit F) :
    unit (mean p n B F) := by
  have hm : Measurable (pins n B) := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).div_const _
  refine ⟨(MixIntegral.mean_measurable p n B
    (hf.1.comp (measurable_boxField _ _))).comp hm,fun X => ?_⟩
  refine ⟨integral_nonneg fun x => (hf.2 _).1,?_⟩
  have hi : Integrable (fun x => F (boxField n B x)) (pinned p n B (pins n B X)).toMeasure :=
    Integrable.of_bound (hf.1.comp (measurable_boxField _ _)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa using hf.norm (boxField n B x))
  exact (integral_mono hi (integrable_const (1:ℝ)) fun x => (hf.2 _).2).trans_eq (by simp)

theorem mean_local (p : Parameters) (hf : Measurable F)
    (hl : ∀ j ∈ exteriorSites B, spinTest n j ∈ regionTests W) :
    Measurable[regionSigma W] (mean p n B F) := by
  have ho : Measurable[regionSigma W] (observe W) := Measurable.of_comap_le le_rfl
  let f (Y : Inside W) : Pins B := fun j => Y ⟨spinTest n j.val,hl _ j.property⟩ / mesh n^3
  have hm : Measurable f := Measurable.of_eval fun j =>
    (measurable_pi_apply (⟨spinTest n j.val,hl _ j.property⟩ : ↥(regionTests W))).div_const _
  exact (MixIntegral.mean_measurable p n B (hf.comp (measurable_boxField _ _))).comp (hm.comp ho)

theorem uncut_kernel (c : Chart p n B J h) (G : (↥B → ℝ) → ℝ) (y : Out c.A → ℝ) :
    kernel c.A J h (quad p n I) (quartic p n I) (G ∘ c.read) y =
      ∫ x, G x ∂(pinned p n B (c.pin y)).toMeasure := by
  unfold kernel Split.law
  rw [Reindex.integral c.e (J := Cut.freeBonds n B) (K := Jl c.A J)
    (h := PinOrder.source p n B (c.pin y)) (g := Split.source c.A J h y)
    (r := quad p n ↥B) (l := quartic p n ↥B)
    (s := left c.A (quad p n I)) (m := left c.A (quartic p n I))
    c.bonds (c.fields y) (fun _ => rfl) (fun _ => rfl) (qpos p n)]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg G ?_)
  funext i
  rw [Chart.read,join_left]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) c.e x i

theorem block (c : Chart p n B J h) {X : (I → ℝ) → Field}
    (sym : ∀ i j, J i j = J j i) (mx : Measurable X) (hf : unit F) (hh : unit H)
    (inside : ∀ φ, F (X φ) = F (boxField n B (c.read φ)))
    (outside : ∀ φ ψ, (∀ i, ¬c.A i → φ i = ψ i) → H (X φ) = H (X ψ))
    (pin : ∀ φ, pins n B (X φ) = c.pin (right c.A φ)) :
    let μ := gibbsMeasure J h (quad p n I) (quartic p n I)
    (∫ φ, F (X φ) * H (X φ) ∂μ) = ∫ φ, mean p n B F (X φ) * H (X φ) ∂μ := by
  let Z := fun φ => F (X φ) * H (X φ)
  have hz : Measurable Z := (hf.1.comp mx).mul (hh.1.comp mx)
  have hb (φ) : |Z φ| ≤ 1 := by
    rw [show Z φ = F (X φ) * H (X φ) from rfl,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh.norm _)).trans (hf.norm _)
  refine (resample c.A J h (quad p n I) (quartic p n I) sym (qpos p n) hz hb).trans ?_
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  let y := right c.A φ
  have same (x : In c.A → ℝ) : H (X (join c.A x y)) = H (X φ) := by
    apply outside
    intro i hi
    exact join_right c.A x y ⟨i,hi⟩
  change kernel c.A J h (quad p n I) (quartic p n I) Z y = mean p n B F (X φ) * H (X φ)
  unfold mean
  rw [pin, ← uncut_kernel c (fun x => F (boxField n B x))]
  unfold kernel Z
  simp only [same, inside, Function.comp_apply, integral_mul_const]
  rfl

theorem test_congr (hh : Test01 W H) {X Y : Field}
    (h : ∀ f ∈ regionTests W, X f = Y f) : H X = H Y := by
  induction hh with
  | zero => rfl
  | ramp hf a k => exact congrArg (Ramp.product a k Finset.univ) (funext fun i => h _ (hf i).1)
  | compl _ ih => exact congrArg (fun x => 1 - x) ih
  | sup _ _ ih₁ ih₂ => exact congrArg₂ max ih₁ ih₂

end Prediction

end QuarticField
end
