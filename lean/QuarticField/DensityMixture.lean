-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinDensity
public import QuarticField.CutContinuity
public import QuarticField.CornerReduction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered LatticeGibbs.Quartic

variable {n s : ℕ} {p : Parameters} {A : Torus n s → Prop}
  {L : In A → Prop} {w D : ℝ} {C : Finset Space}
  {h : Torus n s → ℝ} {x : Out L → ℝ}

/-- Joint continuity of the conditional density before restriction to the
two admissible cubes. In particular endpoint values are unambiguous. -/
theorem density_continuous (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ) :
    Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) => pinDensity p L h z.1 z.2) := by
  let J := interaction (V := Torus n s) n adj
  have hh : Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) => (h,z.2)) :=
    continuous_const.prodMk continuous_snd
  have hs : Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) => source A J h z.2) := by
    simpa only [Function.comp_def] using (source_continuous_joint A J).comp hh
  unfold pinDensity
  refine Continuous.div ?_ ?_ (fun z => (norm_pos p L h z.2).ne')
  · unfold markedMass
    have he : Continuous (fun z : (Out L → ℝ) × (Out A → ℝ) => (source A J h z.2,z.1)) :=
      hs.prodMk continuous_fst
    simpa only [Function.comp_def] using
      (fibre_continuous_joint L (Jl A J) (quad p n _) (quartic p n _) (mesh n)).comp he
  · unfold markNorm
    simpa only [Function.comp_def] using
      (cutZ_continuous (Jl A J) (quad p n _) (quartic p n _) (mesh n)).comp hs

abbrev AdmissibleData (A : Torus n s → Prop) := ↥(rangeSet (Out A) (mesh n))

theorem density_integrable (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {u : Ω → AdmissibleData A} (hu : Measurable u) :
    Integrable (fun t => pinDensity p L h x (u t).val) μ := by
  have hxy : Continuous (fun y : Out A → ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hc : Continuous (pinDensity p L h x) := by
    simpa only [Function.comp_def] using (density_continuous p L h).comp hxy
  obtain ⟨M,hM⟩ := (range_compact (Out A) (mesh n)).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (hc.measurable.comp (measurable_subtypeVal.comp hu)).aestronglyMeasurable
    M (ae_of_all _ fun t => hM _ (u t).property)

/-- This includes point masses and the marginal mixture over the second
set. The same bound in reverse follows by exchanging the two mixtures. -/
theorem MarkedBound.mixtures (bd : MarkedBound p n w D) (cov : Covered L C w)
    (cap : Cut.FieldCap (interaction n adj) h (mesh n))
    {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : Ω → AdmissibleData A} {v : Θ → AdmissibleData A} (hu : Measurable u) (hv : Measurable v)
    (far : ∀ i j, Far C w (u i).val (v j).val) (hx : x ∈ rangeSet (Out L) (mesh n)) :
    (∫ i, pinDensity p L h x (u i).val ∂μ) ≤
      Real.exp (D*C.card) * ∫ j, pinDensity p L h x (v j).val ∂ν := by
  have hi := density_integrable p L h x μ hu
  have hj := density_integrable p L h x ν hv
  have hh (i) : pinDensity p L h x (u i).val ≤
      Real.exp (D*C.card) * ∫ j, pinDensity p L h x (v j).val ∂ν := by
    simpa only [integral_const,probReal_univ,one_smul,integral_const_mul] using
      integral_mono (integrable_const (pinDensity p L h x (u i).val)) (hj.const_mul _)
        (fun j => bd.density cov cap (u i).property (v j).property (far i j) hx)
  simpa only [integral_const,probReal_univ,one_smul] using integral_mono hi (integrable_const _) hh

/-- Fixed-distance comparison for admissible pins in the cut range.
The marked comparison assumes the field cap and requires the sites
where the pins differ to stay away from the covering cubes. -/
theorem fixed_distance_bounds (spin : Inputs.SpinInequalities) (ext : Layer.CornerExtremum p)
    (thin : Layer.ThinBoxes p) (ins : Layer.Insertion p) :
    FixedDistance p ∧ ∀ w : ℝ, 0 < w → w ≤ 1/4 →
      ∃ D, 0 ≤ D ∧ ∀ᶠ n in atTop, MarkedBound p n w D :=
  ⟨fixed_distance spin ext.extremum thin ins,fun _ => marked_bound spin ext.extremum thin ins⟩

end Comparison

end QuarticField
end
