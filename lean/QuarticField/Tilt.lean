-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Spin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open LatticeGibbs.Quartic ProbabilityTheory Real

variable {V : Type} [Fintype V] [DecidableEq V]
variable (J : V → V → ℝ) (h r l : V → ℝ) (i : V)

def addField (t : ℝ) (j : V) := h j + if j = i then t else 0

def centered (c : ℝ) (φ : V → ℝ) := φ i - c

theorem tilt_weight (t c : ℝ) (φ : V → ℝ) :
    weight J h r l φ * exp (t * centered i c φ) =
      exp (-t*c) * weight J (addField h i t) r l φ := by
  rw [weight, weight, ← exp_add, ← exp_add]
  apply congrArg exp
  have eq : logWeight J (addField h i t) r l φ = logWeight J h r l φ + t * φ i := by
    unfold logWeight addField
    simp only [add_mul, add_sub_right_comm, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [eq, centered]; ring

theorem tilt_integrable (hl : ∀ i, 0 < l i) (t c : ℝ) :
    Integrable (fun φ => exp (t * centered i c φ)) (gibbsMeasure J h r l) := by
  apply integrable_gibbsMeasure _ _ _ _ hl
  simp_rw [tilt_weight]
  exact (integrable_weight _ _ _ _ hl).const_mul _

theorem tilt_numerator (hl : ∀ i, 0 < l i) (t c : ℝ) (F : (V → ℝ) → ℝ) :
    (∫ φ, F φ * exp (t * centered i c φ) ∂gibbsMeasure J h r l) =
      exp (-t*c) * (∫ φ, weight J (addField h i t) r l φ * F φ) / partitionFn J h r l := by
  rw [integral_gibbsMeasure J h r l hl, gibbsMean, ← integral_const_mul]
  refine congrArg (fun z => z / partitionFn J h r l) ?_
  apply integral_congr_ae
  filter_upwards with φ
  rw [mul_comm (F φ), ← mul_assoc, tilt_weight, mul_assoc]

theorem tilt_expect (hl : ∀ i, 0 < l i) (t c : ℝ) (F : (V → ℝ) → ℝ) :
    (∫ φ, F φ * exp (t * centered i c φ) ∂gibbsMeasure J h r l) /
        mgf (centered i c) (gibbsMeasure J h r l) t =
      ∫ φ, F φ ∂gibbsMeasure J (addField h i t) r l := by
  have e : mgf (centered i c) (gibbsMeasure J h r l) t =
      exp (-t*c) * partitionFn J (addField h i t) r l / partitionFn J h r l := by
    simpa only [one_mul, mul_one, mgf, partitionFn] using tilt_numerator J h r l i hl t c (fun _ => 1)
  rw [e, tilt_numerator J h r l i hl, integral_gibbsMeasure _ _ _ _ hl, gibbsMean]
  have h₁ := (partitionFn_pos J h r l hl).ne'
  have h₂ := (partitionFn_pos J (addField h i t) r l hl).ne'
  have h₃ := (exp_pos (-t*c)).ne'
  field_simp

theorem tilt_all (hl : ∀ i, 0 < l i) (c : ℝ) :
    interior (integrableExpSet (centered i c) (gibbsMeasure J h r l)) = univ := by
  have eq : integrableExpSet (centered i c) (gibbsMeasure J h r l) = univ :=
    eq_univ_of_forall fun t => tilt_integrable J h r l i hl t c
  rw [eq, interior_univ]

theorem tilt_variance (hl : ∀ i, 0 < l i) (t c : ℝ) :
    let ν := gibbsMeasure J (addField h i t) r l
    iteratedDeriv 2 (cgf (centered i c) (gibbsMeasure J h r l)) t =
      (∫ φ, φ i ^ 2 ∂ν) - (spinMean ν i)^2 := by
  let ν := gibbsMeasure J (addField h i t) r l
  have hp : IsProbabilityMeasure ν := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hi : Integrable (fun φ => φ i) ν := by
    simpa using integrable_coord_pow J (addField h i t) r l hl i 1
  have h2 : Integrable (fun φ => φ i ^ 2) ν := integrable_coord_pow _ _ _ _ hl i 2
  have hcenter : (∫ φ, centered i c φ ∂ν) = spinMean ν i - c := by
    unfold centered spinMean
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
  have hs : (∫ φ, (centered i c φ)^2 ∂ν) =
      (∫ φ, φ i ^ 2 ∂ν) - 2*c * spinMean ν i + c^2 := by
    have e (φ : V → ℝ) : (centered i c φ)^2 = φ i ^ 2 - (2*c) * φ i + c^2 := by
      unfold centered; ring
    simp_rw [e]
    rw [integral_add (h2.sub' (hi.const_mul _)) (integrable_const _), integral_sub h2 (hi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  have ht : t ∈ interior (integrableExpSet (centered i c) (gibbsMeasure J h r l)) := by
    rw [tilt_all J h r l i hl]; trivial
  dsimp only
  rw [iteratedDeriv_two_cgf ht, deriv_cgf ht]
  have ht₂ := tilt_expect J h r l i hl t c (fun φ => centered i c φ ^ 2)
  have ht₁ := tilt_expect J h r l i hl t c (centered i c)
  rw [ht₂, ht₁, hs, hcenter]
  ring

end Cut

end QuarticField
end
