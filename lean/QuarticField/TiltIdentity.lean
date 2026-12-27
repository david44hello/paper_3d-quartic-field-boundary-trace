-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.WeakTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace FieldTilt
open LatticeGibbs.Quartic Real
variable {I : Type} [Fintype I]

theorem gibbs_change (J : I → I → ℝ) (h r l : I → ℝ) (hl : ∀ i, 0 < l i)
    (L : (I → ℝ) → ℝ) (he : ∀ x, weight J 0 r l x * exp (L x) = weight J h r l x) :
    Integrable (fun x => exp (L x)) (gibbsMeasure J 0 r l) ∧
    gibbsMeasure J h r l = (gibbsMeasure J 0 r l).tilted L := by
  have hi : Integrable (fun x => exp (L x)) (gibbsMeasure J 0 r l) := by
    refine integrable_gibbsMeasure _ _ _ _ hl ?_
    simp_rw [he]
    exact integrable_weight J h r l hl
  have hq := isProbabilityMeasure_gibbsMeasure J 0 r l hl
  have hp := isProbabilityMeasure_gibbsMeasure J h r l hl
  have ht := isProbabilityMeasure_tilted hi
  refine ⟨hi, Measure.ext fun S hs => ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (gibbsMeasure J h r l).real S = ((gibbsMeasure J 0 r l).tilted L).real S
  rw [← integral_indicator_one hs, ← integral_indicator_one hs, integral_tilted]
  let f := S.indicator (1 : (I → ℝ) → ℝ)
  have hg : (∫ x, exp (L x) ∂gibbsMeasure J 0 r l) =
      partitionFn J h r l / partitionFn J 0 r l := by
    rw [integral_gibbsMeasure _ _ _ _ hl, gibbsMean]
    simp_rw [he]
    rfl
  simp_rw [smul_eq_mul,hg,div_mul_eq_mul_div]
  rw [integral_div, integral_gibbsMeasure _ _ _ _ hl, integral_gibbsMeasure _ _ _ _ hl,
    gibbsMean,gibbsMean]
  have id (x) : weight J 0 r l x * (exp (L x) * f x) = weight J h r l x * f x := by
    rw [← mul_assoc,he]
  change _ = ((∫ x, weight J 0 r l x * (exp (L x)* f x)) / _) / _
  simp_rw [id]
  have hz := partitionFn_pos J 0 r l hl
  have hw := partitionFn_pos J h r l hl
  field_simp
  rfl

def linear (h : ℝ) (s : ℕ) (X : Field) :=
  h * (side s : ℝ)^3 * X (PeriodTest.normalized s)

theorem linear_local (h : ℝ) (s : ℕ) : Weak.Local (linear h s) :=
  ⟨measurable_const.mul (measurable_pi_apply _),
    fun _ _ hx hy ht => (ht.test hx hy _).const_mul _⟩

def zero (p : Parameters) : Parameters := {p with field := 0}

theorem finite (p : Parameters) (n s : ℕ) :
    Integrable (fun φ => exp (linear p.field s (torusField n s φ))) (periodic (zero p) n s).toMeasure ∧
    (periodic p n s).toMeasure =
      (periodic (zero p) n s).toMeasure.tilted (linear p.field s ∘ torusField n s) := by
  let J := interaction n (@adj (ZMod (period n s)) _)
  let h := fun _ : Torus n s => mesh n^3 * p.field + 0
  let r := fun _ : Torus n s => diagonal p n
  let l := fun _ : Torus n s => p.coupling * mesh n^3
  have hz : (fun _ : Torus n s => mesh n^3 * (0:ℝ) + 0) = 0 := by ext; simp
  have he : (periodic (zero p) n s).toMeasure = gibbsMeasure J 0 r l := by
    unfold periodic QuarticField.law zero
    simp only [coe_gibbsLaw,hz]
    rfl
  rw [he]
  refine gibbs_change J h r l (fun _ => mul_pos p.positive (pow_pos (mesh_pos _) _))
    (linear p.field s ∘ torusField n s) ?_
  intro φ
  have hs : 0 < (side s : ℝ) := by unfold side; positivity
  have ht : linear p.field s (torusField n s φ) = ∑ i, h i * φ i := by
    rw [linear,PeriodTest.recover,PeriodicMass.average]
    unfold h
    rw [← Finset.mul_sum]
    field_simp
    ring
  rw [weight, weight, ← exp_add, Function.comp_apply, ht]
  congr 1
  unfold logWeight
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.zero_apply]; ring

theorem pushed (p : Parameters) (n s : ℕ) :
    (torusState p n s).toMeasure =
      (torusState (zero p) n s).toMeasure.tilted (linear p.field s) := by
  let f := linear p.field s
  have hm := (linear_local p.field s).1
  have ht := measurable_torusField n s
  unfold torusState
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, (finite p n s).2]
  refine Measure.ext fun S hs => ?_
  rw [Measure.map_apply ht hs, tilted_apply_eq_ofReal_integral,
    tilted_apply_eq_ofReal_integral, setIntegral_map hs (hm.exp.div_const _).aestronglyMeasurable
      ht.aemeasurable, integral_map ht.aemeasurable hm.exp.aestronglyMeasurable]
  rfl

theorem squared (p : Parameters) (n s : ℕ) :
    Integrable (fun X => exp (linear p.field s X)^2) (torusState (zero p) n s).toMeasure := by
  have hm := ((linear_local p.field s).1.exp.pow_const 2)
  rw [torusState, ProbabilityMeasure.toMeasure_map]
  apply (integrable_map_measure hm.aestronglyMeasurable
    (measurable_torusField n s).aemeasurable).mpr
  have he (X) : exp (linear p.field s X)^2 = exp (linear (2*p.field) s X) := by
    rw [sq, ← exp_add]
    unfold linear
    congr 1
    ring
  simp only [he]
  exact (finite {p with field := 2*p.field} n s).1

theorem moment (p : Parameters) (hw : Inputs.ChartMoments p) (s : ℕ) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ X, exp (linear p.field s X)^2 ∂(torusState (zero p) n s).toMeasure) ≤ M := by
  obtain ⟨M,hM⟩ := Bump.all_tilts hw p.mass s (2 * (p.field * (side s:ℝ)^3))
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  rw [torusState, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_torusField _ _).aemeasurable
    (((linear_local p.field s).1.exp.pow_const 2).aestronglyMeasurable)]
  refine le_trans (le_of_eq ?_) hn
  change (∫ φ, exp (linear p.field s (torusField n s φ))^2 ∂(periodic (zero p) n s).toMeasure) =
    ∫ φ, exp (2*(p.field*(side s:ℝ)^3)*PeriodicMass.average s n φ) ∂(periodic (zero p) n s).toMeasure
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [linear, PeriodTest.recover, sq, ← exp_add]
  congr 1
  ring

/-- Change the constant field at fixed side. The limit is the literal
exponential tilt, with a finite nonzero normalization. -/
theorem at_field (p : Parameters) (hw : Inputs.ChartMoments p) {s : ℕ} {Q : State}
    (h : LocalWeak (fun n => torusState (zero p) n s) Q) :
    ∃ T : State, T.toMeasure = Q.toMeasure.tilted (linear p.field s) ∧
      LocalWeak (fun n => torusState p n s) T := by
  obtain ⟨M,hM⟩ := moment p hw s
  exact Weak.tilted_limit h (linear_local p.field s) (B := M)
    (hM.mono fun n hn => ⟨squared p n s,hn⟩) _
    (fun _ => Evaluation.torus_law _ _ _) (fun n => pushed p n s)

/-- Full reference-volume conclusion conditional on the precompactness
and the high-mass weak limits from the first part of Proposition 3.2. -/
theorem references {p : Parameters} (h : ReferencePair.Bound p)
    (hw : Inputs.ChartMoments p) (pre : ReferencePair.Precompact p)
    (large : ReferencePair.LargeMass p) :
    ∀ᶠ j in atTop, ∃ Q T, Reference (zero p) (Threshold.refIndex j) Q ∧
      Reference p (Threshold.refIndex j) T ∧
      T.toMeasure = Q.toMeasure.tilted (linear p.field (Threshold.refIndex j)) := by
  filter_upwards [ReferencePair.zero_field h pre large p.mass] with j hj
  obtain ⟨Q,hQ⟩ := hj
  obtain ⟨T,he,hT⟩ := at_field p hw (s := Threshold.refIndex j) (Q := Q) hQ
  have hs : side (Threshold.refIndex j) = 2^(j+1) := by exact_mod_cast Threshold.ref_side j
  exact ⟨Q,T,⟨⟨j+1,hs⟩,hQ⟩,⟨⟨j+1,hs⟩,hT⟩,he⟩

end FieldTilt

end QuarticField
end
