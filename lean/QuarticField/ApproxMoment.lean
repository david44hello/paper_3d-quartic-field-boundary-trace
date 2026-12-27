-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ApproxTight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At each prescribed mean square error, one finite-dimensional space
works for the entire tail. The coupling may vary with the index. -/
def ApproxMoment (μ : ℕ → ProbabilityMeasure E) (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧
    ∀ᶠ n in atTop, ∃ ν : ProbabilityMeasure (E × E), ν.map Prod.fst = μ n ∧
      (∀ᵐ z ∂ν.toMeasure, z.2 ∈ V) ∧
      Integrable (fun z => ‖z.2‖^2) ν.toMeasure ∧
      (∫ z, ‖z.2‖^2 ∂ν.toMeasure) ≤ C ∧
      Integrable (fun z => ‖z.1 - z.2‖^2) ν.toMeasure ∧
      (∫ z, ‖z.1 - z.2‖^2 ∂ν.toMeasure) ≤ δ

namespace ApproxMoment

/-- Markov's inequality for a squared norm, with a real error budget. -/
theorem norm_tail {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {ν : Measure Ω} [IsFiniteMeasure ν] {g : Ω → F} {r t : ℝ} (hr : 0 < r)
    (hi : Integrable (fun x => ‖g x‖^2) ν)
    (hb : (∫ x, ‖g x‖^2 ∂ν) ≤ r^2 * t) :
    ν {x | r ≤ ‖g x‖} ≤ ENNReal.ofReal t := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all ν fun x => sq_nonneg ‖g x‖) hi (r^2)
  have ht := ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (hm.trans hb) (pow_pos hr 2))
  rw [ofReal_measureReal] at ht
  exact (measure_mono (fun x hx => pow_le_pow_left₀ hr.le hx 2)).trans ht

/-- The ball is taken in the approximating subspace and included in E. -/
def ball (V : Submodule ℝ E) (R : ℝ) : Set E :=
  Subtype.val '' Metric.closedBall (0 : V) R

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_ball (V : Submodule ℝ E) [FiniteDimensional ℝ V] (R : ℝ) :
    IsCompact (ball V R) := by
  let _ := FiniteDimensional.proper_real V
  exact (isCompact_closedBall (0 : V) R).image continuous_subtypeVal

/-- The compact ball misses the first coordinate by more than d only
if the second coordinate is large or the coupling error is large.
Use the open d-neighborhood for the measurable marginal event. -/
theorem coupling_bound {ν : ProbabilityMeasure (E × E)} {V : Submodule ℝ E}
    {R d a b : ℝ} (hR : 0 < R) (hd : 0 < d) (hV : ∀ᵐ z ∂ν.toMeasure, z.2 ∈ V)
    (hi : Integrable (fun z => ‖z.2‖^2) ν.toMeasure)
    (hb : (∫ z, ‖z.2‖^2 ∂ν.toMeasure) ≤ R^2 * a)
    (hie : Integrable (fun z => ‖z.1 - z.2‖^2) ν.toMeasure)
    (he : (∫ z, ‖z.1 - z.2‖^2 ∂ν.toMeasure) ≤ d^2 * b) :
    (ν.map Prod.fst).toMeasure {x | ¬ ∃ y ∈ ball V R, dist x y ≤ d} ≤
      ENNReal.ofReal a + ENNReal.ofReal b := by
  have sub : {x | ¬ ∃ y ∈ ball V R, dist x y ≤ d} ⊆ (Metric.thickening d (ball V R))ᶜ := by
    intro x hx hnear
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hnear
    exact hx ⟨y, hy, hxy.le⟩
  refine (measure_mono sub).trans ?_
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_fst Metric.isOpen_thickening.measurableSet.compl]
  have ht := norm_tail (g := Prod.snd) hR hi hb
  have herr := norm_tail (g := fun z : E × E => z.1 - z.2) hd hie he
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add ht herr))
  filter_upwards [hV] with z hz
  intro hfar
  by_cases hy : R ≤ ‖z.2‖
  · exact Or.inl hy
  right
  change d ≤ ‖z.1 - z.2‖
  change z.1 ∉ Metric.thickening d (ball V R) at hfar
  refine le_of_not_gt fun hnear => hfar (Metric.mem_thickening_iff.mpr ?_)
  exact ⟨z.2, ⟨⟨z.2, hz⟩, mem_closedBall_zero_iff.mpr (lt_of_not_ge hy).le, rfl⟩,
    (dist_eq_norm z.1 z.2).trans_lt hnear⟩

end ApproxMoment

/-- A uniform second moment of finite-dimensional approximants and
arbitrarily small mean square coupling errors give compact approximation. -/
theorem ApproxTight.of_moment {μ : ℕ → ProbabilityMeasure E} {C : ℝ}
    (hC : 0 < C) (h : ApproxMoment μ C) : ApproxTight μ := by
  intro d hd ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨∅, isCompact_empty, Eventually.of_forall fun _ => le_top⟩
  let t := ε.toReal / 2
  have ht : 0 < t := half_pos (ENNReal.toReal_pos hε.ne' htop)
  let R := Real.sqrt (C / t)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hC ht)
  have hbudget : R^2 * t = C := by
    rw [show R^2 = C / t from Real.sq_sqrt (div_pos hC ht).le, div_mul_cancel₀ _ ht.ne']
  obtain ⟨V, hV, htail⟩ := h (d^2 * t) (mul_pos (pow_pos hd 2) ht)
  refine ⟨ApproxMoment.ball V R, ApproxMoment.compact_ball V R, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨ν, hν, hv, hi, hb, hie, he⟩ := hn
  rw [← hν]
  refine (ApproxMoment.coupling_bound hR hd hv hi (hb.trans_eq hbudget.symm) hie he).trans ?_
  rw [← ENNReal.ofReal_add ht.le ht.le, show t + t = ε.toReal from add_halves _,
    ENNReal.ofReal_toReal htop]

end QuarticField
end
