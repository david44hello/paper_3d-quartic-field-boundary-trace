-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Bump
public import QuarticField.LatticeIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology
namespace QuarticField

open Threshold

/-- Translation averaging for a signed test. Distinct lattice sites may
wrap to the same torus site, so no chart restriction is needed. -/
theorem torus_second_ge_spatialSecond {p : Parameters} (hp : p.field = 0)
    (f : Test) (n s : ℕ) :
    (mesh n ^ 3 * ∑' i : Site, f (point n i)) ^ 2 * spatialSecond p p.mass n s ≤
      ∫ X, (X f) ^ 2 ∂(torusState p n s).toMeasure := by
  obtain ⟨S, hS⟩ := Evaluation.sites_finite n f.hasCompactSupport.isCompact
  have hz (i : Site) (hi : i ∉ S) : f (point n i) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hi (hS i h)
  let u : ↥S → Torus n s := fun i => Critical.wrap n s i.val
  let w : ↥S → ℝ := fun i => mesh n ^ 3 * f (point n i.val)
  have mass : mesh n ^ 3 * ∑' i : Site, f (point n i) = ∑ i, w i := by
    rw [tsum_eq_sum hz, Finset.mul_sum, ← Finset.sum_coe_sort]
  have smear (φ : Torus n s → ℝ) : torusField n s φ f = Bump.linear w u φ := by
    rw [torusField, tsum_eq_sum (s := S) (fun i hi => by rw [hz i hi, zero_mul]),
      Finset.mul_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have law : PeriodicMass.torus p s n p.mass = periodic p n s := by
    unfold PeriodicMass.torus
    rw [← hp]
  have hm : Measurable (fun X : Field => (X f) ^ 2) := (measurable_pi_apply f).pow_const 2
  rw [mass, torusState, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField n s).aemeasurable hm.aestronglyMeasurable, ← law]
  simp_rw [smear]
  exact Bump.projection p p.mass w u

/-- For a test of integral one, the mesh threshold works simultaneously
for all torus sides and all positive lower bounds on the spatial second moment. -/
theorem cold_second {p : Parameters} (hp : p.field = 0) (f : Test) (hf : (∫ x, f x) = 1) :
    ∀ᶠ n in atTop, ∀ s (c : ℝ), 0 < c → c ≤ spatialSecond p p.mass n s →
      c / 4 ≤ ∫ X, (X f) ^ 2 ∂(torusState p n s).toMeasure := by
  have ht := lattice_integral f
  rw [hf] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn
  intro s c hc hs
  refine le_trans ?_ (torus_second_ge_spatialSecond hp f n s)
  calc
    c / 4 = ((1:ℝ)/2) ^ 2 * c := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hn.le 2) hs hc.le (sq_nonneg _)

end QuarticField
end
