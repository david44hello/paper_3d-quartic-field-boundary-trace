-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

theorem LocallyHMinus3.neg {X : Field} (h : LocallyHMinus3 X) :
    LocallyHMinus3 (-X) := by
  refine ⟨fun f g => ?_, fun c f => ?_, fun K hK => ?_⟩
  · simp only [Pi.neg_apply, h.1, neg_add]
  · simp only [Pi.neg_apply, h.2.1, mul_neg]
  · obtain ⟨C, hC, hb⟩ := h.2.2 K hK
    refine ⟨C, hC, fun f hf g hg => ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hb f hf g hg

theorem FieldLaw.neg {P : State} (h : FieldLaw P) : FieldLaw (P.map Neg.neg) := by
  obtain ⟨ν, rfl⟩ := h
  let flip : SobolevField → SobolevField := fun X => ⟨-X.val, X.property.neg⟩
  have hm : Measurable flip := measurable_subtypeVal.neg.subtype_mk
  refine ⟨ν.map flip, ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_subtypeVal hm,
    Measure.map_map measurable_neg measurable_subtypeVal]
  rfl

theorem LocalConvergence.neg {X : ℕ → Field} {Y : Field} (h : LocalConvergence X Y) :
    LocalConvergence (fun n => -X n) (-Y) := by
  intro K hK ε hε
  filter_upwards [h K hK ε hε] with n hn
  intro f hf hb
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hn f hf hb

/-- Spin reversal preserves convergence of the laws, including their Sobolev realizations. -/
theorem LocalWeak.neg {P : ℕ → State} {Q : State} (h : LocalWeak P Q) :
    LocalWeak (fun n => (P n).map Neg.neg) (Q.map Neg.neg) := by
  refine ⟨h.1.neg, fun n => (h.2.1 n).neg, fun F hf => ?_⟩
  obtain ⟨C, hC⟩ := hf.2.1
  have hc : ContinuousObservable (F ∘ Neg.neg) :=
    ⟨hf.1.comp measurable_neg, ⟨C, fun X => hC (-X)⟩, fun X Y hx hy hl =>
      hf.2.2 _ _ (fun n => (hx n).neg) hy.neg hl.neg⟩
  simp_rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_neg.aemeasurable hf.1.aestronglyMeasurable]
  exact h.2.2 _ hc

variable {p : Parameters}

/-- At zero applied field, negating the pins negates the full linear source.
The finite spin change of variables therefore exchanges the two uncut laws. -/
theorem pinned_neg (h0 : p.field = 0) (n : ℕ) (B : Finset Site) (η : Pins B) :
    pinned p n B (-η) = (pinned p n B η).map Neg.neg := by
  have hs : PinOrder.source p n B (-η) = -PinOrder.source p n B η := by
    funext i
    simp only [PinOrder.source, h0, mul_zero, zero_add, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  have hf : Measurable (A.indicator (1 : (↥B → ℝ) → ℝ)) := measurable_one.indicator hA
  rw [← integral_indicator_one hA, ← integral_indicator_one hA,
    ProbabilityMeasure.toMeasure_map, integral_map measurable_neg.aemeasurable
      hf.aestronglyMeasurable]
  have he := Cut.flip_expect (Cut.freeBonds n B) (PinOrder.source p n B η)
    (p.bare n) (mesh_pos n) p.positive (A.indicator 1)
  rw [← hs] at he
  exact he.symm

/-- The extension by zero and the lattice smear commute with spin reversal. -/
theorem pinnedField_neg (h0 : p.field = 0) (n : ℕ) (B : Finset Site) (η : Pins B) :
    pinnedField p n B (-η) = (pinnedField p n B η).map Neg.neg := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pinnedField, pinnedField, pinned_neg h0]
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_boxField n B) measurable_neg,
    Measure.map_map measurable_neg (measurable_boxField n B)]
  congr 1
  funext φ f
  simp only [Function.comp_apply, boxField, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem fixedBox_neg (h0 : p.field = 0) (n R : ℕ) :
    fixedBox p n R false = (fixedBox p n R true).map Neg.neg :=
  pinnedField_neg h0 n (cube n R) (fixedPins n R true)

/-- Proposition 8.1. The two uncut limits use the same sequence of meshes,
so uniqueness of the limiting cylinder expectations identifies the lower law. -/
theorem ExtremalApprox.neg {lo hi : State} (h : ExtremalApprox p lo hi)
    (h0 : p.field = 0) : lo = hi.map Neg.neg := by
  obtain ⟨_, _, ⟨n, _, _, _, hl, hh⟩, _⟩ := h
  have hflip := hh.neg
  simp_rw [← fixedBox_neg h0] at hflip
  exact Orthants.determines _ _ hl.1 hflip.1 fun _ hf =>
    tendsto_nhds_unique (hl.cylinder hf) (hflip.cylinder hf)

end QuarticField
end
