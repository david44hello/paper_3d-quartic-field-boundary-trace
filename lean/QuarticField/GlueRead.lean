-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.StandardField

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped Patch

/-- Coordinatewise agreement almost everywhere suffices for each event
in a product sigma algebra, even on an uncountable product. -/
theorem ae_mem_of_coordinates {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → I → ℝ} (h : ∀ i, ∀ᵐ ω ∂μ, X ω i = Y ω i)
    {A : Set (I → ℝ)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, X ω ∈ A ↔ Y ω ∈ A := by
  let m : MeasurableSpace (I → ℝ) :=
    { MeasurableSet' := fun B => ∀ᵐ ω ∂μ, X ω ∈ B ↔ Y ω ∈ B
      measurableSet_empty := ae_of_all _ fun _ => Iff.rfl
      measurableSet_compl := fun _ he => he.mono fun _ hw => not_congr hw
      measurableSet_iUnion := fun B he => by
        filter_upwards [ae_all_iff.mpr he] with ω hw
        simp only [mem_iUnion, hw] }
  have hm : MeasurableSpace.pi (X := fun _ : I => ℝ) ≤ m := by
    apply iSup_le
    intro i B hB
    obtain ⟨S, _, rfl⟩ := hB
    change ∀ᵐ ω ∂μ, X ω i ∈ S ↔ Y ω i ∈ S
    filter_upwards [h i] with ω hw
    rw [hw]
  exact hm A hA

/-- Extend the identity on the Sobolev subspace measurably to all raw fields. -/
theorem field_retraction :
    ∃ R : Field → SobolevField, Measurable R ∧ ∀ X : SobolevField, R X.val = X := by
  have hz : LocallyHMinus3 (0 : Field) := by
    refine ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => ⟨0, le_rfl, ?_⟩⟩
    intro f _ g _
    simp
  let : Nonempty SobolevField := ⟨⟨0, hz⟩⟩
  have hm : Measurable[MeasurableSpace.comap (Subtype.val : SobolevField → Field) inferInstance]
      (id : SobolevField → SobolevField) := measurable_id
  obtain ⟨R, hR, he⟩ := hm.exists_eq_measurable_comp (f := (Subtype.val : SobolevField → Field))
  exact ⟨R, hR, fun X => (congrFun he X).symm⟩

/-- A countable separating family in the target gives one exceptional
null set for the values of a measurable function of all coordinates. -/
theorem ae_read_of_coordinates {Ω I S : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]
    {X Y : Ω → I → ℝ} (h : ∀ i, ∀ᵐ ω ∂μ, X ω i = Y ω i)
    {R : (I → ℝ) → S} (hR : Measurable R) :
    ∀ᵐ ω ∂μ, R (X ω) = R (Y ω) := by
  obtain ⟨A, hc, hm, sep⟩ := exists_countable_separating S MeasurableSet univ
  have hs : ∀ᵐ ω ∂μ, ∀ B ∈ A, R (X ω) ∈ B ↔ R (Y ω) ∈ B :=
    (ae_ball_iff hc).mpr fun B hB => ae_mem_of_coordinates h (hR (hm B hB))
  filter_upwards [hs] with ω hω
  exact sep _ (mem_univ _) _ (mem_univ _) hω

/-- Assemble scalar readers into a common gluing map. The map works under
every realization of every law in the family on the Sobolev field space. -/
theorem glue_read {D U : Set Space} {family : Set State}
    (h : ∀ f : Test, ∃ r : Inside D × Inside U → ℝ, Measurable r ∧
      ∀ P ∈ family, (fun X => r (observe D X, observe U X)) =ᵐ[P.toMeasure] (fun X => X f)) :
    ∃ G : Inside D × Inside U → SobolevField, Measurable G ∧
      ∀ P ∈ family, ∀ ν : ProbabilityMeasure SobolevField, ν.map Subtype.val = P →
        ∀ᵐ X ∂ν.toMeasure, G (observe D X.val, observe U X.val) = X := by
  choose r hr he using h
  let raw : Inside D × Inside U → Field := fun z f => r f z
  have hm : Measurable raw := Measurable.of_eval hr
  obtain ⟨R, hR, hret⟩ := field_retraction
  refine ⟨R ∘ raw, hR.comp hm, ?_⟩
  intro P hp ν hν
  let Y : SobolevField → Field := fun X => raw (observe D X.val, observe U X.val)
  have ha (f : Test) : ∀ᵐ X ∂ν.toMeasure, Y X f = X.val f := by
    have hh := he f P hp
    rw [← hν, ProbabilityMeasure.toMeasure_map] at hh
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable hh
  filter_upwards [ae_read_of_coordinates (X := Y) (Y := Subtype.val) ha hR] with X hx
  exact hx.trans (hret X)

end QuarticField
end
