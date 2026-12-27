-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Split

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Split
open LatticeGibbs.Quartic

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable (J : I → I → ℝ) (h r l : I → ℝ)

def law (y : Out A → ℝ) :=
  gibbsMeasure (Jl A J) (source A J h y) (left A r) (left A l)

def kernel (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ x, F (join A x y) ∂law A J h r l y

def marginal (y : Out A → ℝ) :=
  (∫ x, inside A J h r l y x) * outside A J h r l y / partitionFn J h r l

theorem marginal_pos (hl : ∀ i, 0 < l i) (y : Out A → ℝ) :
    0 < marginal A J h r l y :=
  div_pos (mul_pos (partitionFn_pos (Jl A J) (source A J h y) (left A r) (left A l)
    (fun i => hl i.val)) (weight_pos _ _ _ _ _)) (partitionFn_pos J h r l hl)

theorem integration (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    (F : (I → ℝ) → ℝ) (hi : Integrable (fun φ => weight J h r l φ * F φ)) :
    (∫ φ, F φ ∂gibbsMeasure J h r l) =
      ∫ y, marginal A J h r l y * kernel A J h r l F y := by
  rw [integral_gibbsMeasure J h r l hl, gibbsMean, fubini A _ hi, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hp := partitionFn_pos (Jl A J) (source A J h y) (left A r) (left A l)
    (fun i => hl i.val)
  have he (x : In A → ℝ) : weight J h r l (join A x y) * F (join A x y) =
      outside A J h r l y * (inside A J h r l y x * F (join A x y)) := by
    rw [factor_join A J h r l sym]; ring
  simp_rw [he]
  rw [integral_const_mul, marginal, kernel, law,
    integral_gibbsMeasure _ _ _ (left A l) (fun i => hl i.val), gibbsMean]
  let Z := partitionFn (Jl A J) (source A J h y) (left A r) (left A l)
  let V := ∫ x, inside A J h r l y x * F (join A x y)
  change (outside A J h r l y * V) / _ = Z * outside A J h r l y / _ * (V / Z)
  have hz : 0 < Z := hp
  rw [show Z * outside A J h r l y / partitionFn J h r l * (V / Z) =
    (Z * (V / Z)) * outside A J h r l y / partitionFn J h r l by ring,
    mul_div_cancel₀ _ hz.ne', mul_comm V]

theorem bounded_weight (hl : ∀ i, 0 < l i) {F : (I → ℝ) → ℝ}
    (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    Integrable (fun φ => weight J h r l φ * F φ) := by
  have h' := (integrable_weight J h r l hl).bdd_mul hf.aestronglyMeasurable
    (c := M) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  simpa only [mul_comm] using h'

theorem disintegrate (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {F : (I → ℝ) → ℝ} {H : (Out A → ℝ) → ℝ}
    (hf : Measurable F) (hh : Measurable H) {M B : ℝ}
    (hb : ∀ φ, |F φ| ≤ M) (hu : ∀ y, |H y| ≤ B) :
    (∫ φ, F φ * H (right A φ) ∂gibbsMeasure J h r l) =
      ∫ y, marginal A J h r l y * (kernel A J h r l F y * H y) := by
  have hmr : Measurable (right A) := Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [integration A J h r l sym hl (fun φ => F φ * H (right A φ)) (bounded_weight _ _ _ _ hl
    (F := fun φ => F φ * H (right A φ)) (hf.mul (hh.comp hmr))
    (M := M*B) (fun φ => by
      rw [abs_mul]
      exact mul_le_mul (hb _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hb φ))))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  unfold kernel
  simp_rw [(projections A _ y).2]
  rw [integral_mul_const]

theorem total_mass (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i) :
    (∫ y, marginal A J h r l y) = 1 := by
  have hP := isProbabilityMeasure_gibbsMeasure J h r l hl
  have h1 (y) : kernel A J h r l (fun _ => 1) y = 1 := by
    have hp : IsProbabilityMeasure (law A J h r l y) :=
      isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun i => hl i.val)
    simp [kernel]
  have ht := integration A J h r l sym hl (fun _ => 1)
    (by simpa only [mul_one] using integrable_weight J h r l hl)
  simpa only [h1, mul_one, integral_const, probReal_univ, one_smul] using ht.symm

end Split

end QuarticField
end
