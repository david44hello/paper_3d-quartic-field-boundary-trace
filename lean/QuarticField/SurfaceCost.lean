-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusCost
public import QuarticField.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Comparison Inputs Real
variable {p : Parameters} {n R : ℕ} {D : ℝ}

/-- Surface cost on all measurable events of the actual restricted spins.
The factor of two comes from cutting the periodic reference alone. -/
theorem event_bound (hr : 0 < R) (hd : 0 ≤ D) (h : SeparatedTests p n D)
    (hc : 1/2 ≤ (periodic p n (4*R-1)).toMeasure.real
      (rangeSet (Torus n (4*R-1)) (mesh n))) (b : Bool) :
    (innerLaw p n R b).toMeasure ≤
      ENNReal.ofReal (2 * exp (650*D*(R:ℝ)^2)) • (innerPeriodic p n R).toMeasure := by
  refine Measure.le_iff.mpr fun E hE => ?_
  let F := E.indicator (1 : (↥(cube n R) → ℝ) → ℝ)
  have hf : Measurable F := measurable_const.indicator hE
  have hb (φ) : F φ ∈ Icc 0 1 := by
    by_cases hh : φ ∈ E <;> simp [F,hh]
  have he := cut_compare h hr hf hb (fixed_admissible n (2*R) b)
  have hg := remove_cut hc (hf.comp onTorus_meas) (fun φ => hb _)
  have hm : (innerLaw p n R b).toMeasure.real E ≤
      exp (D*(centers R).card) * (2 * (innerPeriodic p n R).toMeasure.real E) := by
    rw [← integral_indicator_one hE, ← integral_indicator_one hE, innerLaw, innerPeriodic,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map inBox_meas.aemeasurable hf.aestronglyMeasurable,
      integral_map onTorus_meas.aemeasurable hf.aestronglyMeasurable]
    exact he.trans (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  have hD : D*(centers R).card ≤ 650*D*(R:ℝ)^2 := by
    have hh : ((centers R).card:ℝ) ≤ 650*(R:ℝ)^2 := by exact_mod_cast centers_card hr
    exact (mul_le_mul_of_nonneg_left hh hd).trans_eq (by ring)
  have hs := hm.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hD)
    (mul_nonneg (by norm_num) measureReal_nonneg))
  rw [show exp (650*D*(R:ℝ)^2) * (2 * (innerPeriodic p n R).toMeasure.real E) =
        2 * exp (650*D*(R:ℝ)^2) * (innerPeriodic p n R).toMeasure.real E by ring] at hs
  have hle := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ofReal_measureReal] at hle
  exact hle

theorem surface_cost (spin : SpinInequalities) (h : QuarterComparison p) : SurfaceCost p := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨650*D,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with R hr
  filter_upwards [hd,periodic_half p spin (4*R-1)] with n hn hc
  exact event_bound hr hD hn hc

/-- Theorem 1.1, given the fixed-distance comparison and Section 5
constructions. The implication to the conditional equations and all
steps of Section 6 use only the stated inputs. -/
theorem bounded_markov {K : Specification}
    (spin : SpinInequalities) (pair : PairInequalities) (add : AddBonds)
    (ghs : GHS p) (hm : InteriorMean p)
    (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p)
    (h : QuarterComparison p) (common : CommonLaws p K) (density : UniformDensities p)
    (hex : ∃ P, BoxLimit p P) (back : ∀ P, DLR p K P → BoxLimit p P)
    (ap : Mesh.InteriorApprox p K) : BoundedMarkov p K := by
  refine ⟨common,hex,fun P => ⟨fun hp => hp.dlr density common,back P⟩,density,?_⟩
  intro hu
  obtain ⟨P,hp⟩ := hex
  exact unique_of_cost spin ap ⟨P,hp.dlr density common⟩ (surface_cost spin h)
    (concentration spin pair add ghs hm dom small dir bump hu)

end BoundaryCost

end QuarticField
end
