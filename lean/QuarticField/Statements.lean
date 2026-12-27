-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped ContDiff ENNReal

theorem measurable_translateField (z : Space) : Measurable (translateField z) :=
  Measurable.of_eval fun f => measurable_pi_apply (translateTest z f)

theorem unique_separated {p : Parameters} {K : Specification}
    (hex : ∃ lo hi, Endpoints p K lo hi)
    (hend : ∀ lo hi, Endpoints p K lo hi → SpatialMarkov lo ∧ SpatialMarkov hi)
    (hu : ∃! P, DLR p K P) (P : State) (hP : DLR p K P) : SpatialMarkov P := by
  obtain ⟨lo, hi, h⟩ := hex
  rw [hu.unique hP h.1]
  exact (hend _ _ h).1

end QuarticField
end
