-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Enclosures
public import QuarticField.Cover

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open LatticeGibbs.Quartic Split

variable {I : Type} [Fintype I]

def rangeSet (I : Type) [Fintype I] (a : ℝ) := Cut.admitted a (Finset.univ : Finset I)

theorem range_meas (I : Type) [Fintype I] (a : ℝ) :
    MeasurableSet (rangeSet I a) := Cut.measurable_admitted _ _

def cutZ (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) :=
  ∫ x in rangeSet I a, weight J h r l x

theorem fraction (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) (hl : ∀ i, 0 < l i) :
    cutZ J h r l a =
      (gibbsMeasure J h r l).real (rangeSet I a) * partitionFn J h r l := by
  rw [← integral_indicator_one (range_meas I a), integral_gibbsMeasure J h r l hl, gibbsMean,
    div_mul_cancel₀ _ (partitionFn_pos J h r l hl).ne']
  rw [cutZ, ← integral_indicator (range_meas I a)]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ rangeSet I a <;> simp [hx])

theorem transfer_cut {J : I → I → ℝ} {h r l : I → ℝ} {a c : ℝ} (hl : ∀ i, 0 < l i)
    (hcost : Cut.Cost (gibbsMeasure J h r l) a c)
    (hs : 2 * (Fintype.card I:ℝ) * Real.exp (-c / Real.sqrt a) ≤ 1/2) :
    1/2 * partitionFn J h r l ≤ cutZ J h r l a ∧ cutZ J h r l a ≤ partitionFn J h r l := by
  have := isProbabilityMeasure_gibbsMeasure J h r l hl
  have hz := (partitionFn_pos J h r l hl).le
  rw [fraction J h r l a hl]
  have hbad := (hcost.2 Finset.univ).2.1
  rw [Finset.card_univ] at hbad
  have h1 := probReal_add_probReal_compl (μ := gibbsMeasure J h r l) (range_meas I a)
  have hlo : 1/2 ≤ (gibbsMeasure J h r l).real (rangeSet I a) := by
    unfold rangeSet at *
    linarith only [h1,hs,hbad]
  refine ⟨mul_le_mul_of_nonneg_right hlo hz, mul_le_of_le_one_left hz ?_⟩
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem all_split (A : I → Prop) [DecidablePred A] (a : ℝ) :
    rangeSet I a = joint A (rangeSet (In A) a) (rangeSet (Out A) a) := by
  ext φ
  constructor
  · intro h
    exact ⟨fun i _ => h i.val (Finset.mem_univ _), fun i _ => h i.val (Finset.mem_univ _)⟩
  · intro h i _
    by_cases hi : A i
    · exact h.1 ⟨i,hi⟩ (Finset.mem_univ _)
    · exact h.2 ⟨i,hi⟩ (Finset.mem_univ _)

def fibre (A : I → Prop) [DecidablePred A] (J : I → I → ℝ) (h r l : I → ℝ)
    (a : ℝ) (y : Out A → ℝ) :=
  cutZ (Jl A J) (source A J h y) (left A r) (left A l) a * outside A J h r l y

theorem decomposition (A : I → Prop) [DecidablePred A] {J : I → I → ℝ}
    (h r l : I → ℝ) (a : ℝ) (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i) :
    cutZ J h r l a = ∫ y in rangeSet (Out A) a, fibre A J h r l a y ∧
    IntegrableOn (fibre A J h r l a) (rangeSet (Out A) a) := by
  let F := (rangeSet I a).indicator (weight J h r l)
  have hi : Integrable F := (integrable_weight J h r l hl).indicator (range_meas _ _)
  have eq : (fun y => ∫ x, F (join A x y)) =
      (rangeSet (Out A) a).indicator (fibre A J h r l a) := by
    ext y
    unfold F
    rw [all_split A]
    by_cases hy : y ∈ rangeSet (Out A) a
    · rw [Set.indicator_of_mem hy, fibre, cutZ, ← integral_mul_const, ← integral_indicator
        (range_meas _ _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ rangeSet (In A) a
      · simp [Set.indicator, joint, (projections A x y).1, (projections A x y).2,
          hx, hy, factor_join A J h r l sym, inside]
      · simp [Set.indicator, joint, (projections A x y).1, hx]
    · simp [Set.indicator, joint, (projections A _ y).2, hy]
  have hi' : Integrable (fun y => ∫ x, F (join A x y)) :=
    ((preserving A).integrable_comp_of_integrable hi).integral_prod_right
  rw [eq] at hi'
  refine ⟨?_, (integrable_indicator_iff (range_meas _ _)).mp hi'⟩
  rw [cutZ, ← integral_indicator (range_meas I a), fubini A F hi, eq,
    integral_indicator (range_meas _ _)]

end Comparison

end QuarticField
end
