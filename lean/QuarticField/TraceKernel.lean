-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.StandardField
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
namespace QuarticField.TraceKernel

open scoped QuarticField.Patch

theorem observe_meas (D : Set Space) : Measurable (fun X : SobolevField => observe D X.val) :=
  (measurable_observe D).comp measurable_subtypeVal

/-- Restrict a whole distribution sampled by a kernel. Each output law
comes from a probability on Sobolev fields, including at exceptional traces. -/
def restrict (D : Set Space) (K : Kernel Trace SobolevField) : InteriorKernel D :=
  K.map (fun X => observe D X.val)

theorem restrict_apply (D : Set Space) (K : Kernel Trace SobolevField) (t : Trace) :
    restrict D K t = (K t).map (fun X => observe D X.val) :=
  Kernel.map_apply _ (observe_meas D) _

theorem restrict_markov (D : Set Space) (K : Kernel Trace SobolevField) [IsMarkovKernel K] :
    IsMarkovKernel (restrict D K) := by
  constructor
  intro t
  rw [restrict_apply]
  constructor
  rw [Measure.map_apply (observe_meas D) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem restrict_supported (D : Set Space) (K : Kernel Trace SobolevField) [IsMarkovKernel K]
    (t : Trace) : ∃ ν : ProbabilityMeasure SobolevField,
    (ν : Measure SobolevField).map (fun X => observe D X.val) = restrict D K t :=
  ⟨⟨K t,inferInstance⟩,(restrict_apply D K t).symm⟩

local instance : Nonempty SobolevField := by
  refine ⟨⟨0,?_,?_,?_⟩⟩
  · intro f g; simp
  · intro c f; simp
  · intro K _
    exact ⟨0,le_rfl,fun f _ g _ => by simp⟩

/-- The sigma algebra on the subtype is induced by the inclusion into
the product of test coordinates. Factor its identity through the inclusion
using the standard Borel structure on the target. -/
theorem realization_exists : ∃ Y : Field → SobolevField, Measurable Y ∧
    ∀ q : SobolevField, Y q.val = q := by
  have hm : Measurable[MeasurableSpace.comap (Subtype.val : SobolevField → Field) inferInstance]
      (id : SobolevField → SobolevField) := measurable_id
  obtain ⟨Y,hY,he⟩ := hm.exists_eq_measurable_comp (f := (Subtype.val : SobolevField → Field))
  exact ⟨Y,hY,fun q => (congrFun he q).symm⟩

def realize : Field → SobolevField := realization_exists.choose

theorem measurable_realize : Measurable realize := realization_exists.choose_spec.1

@[simp] theorem realize_val (q : SobolevField) : realize q.val = q :=
  realization_exists.choose_spec.2 q

variable {P : State} {γ : TraceMap}

/-- Equality for each measurable observable is enough, without asserting
measurability of the diagonal in the uncountable coordinate product. -/
theorem realize_ae (hp : FieldLaw P) {F : Field → ℝ} (hf : Measurable F) :
    (fun X => F (realize X).val) =ᵐ[P.toMeasure] F := by
  obtain ⟨ν,rfl⟩ := hp
  rw [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun X => F (realize X).val) :=
    hf.comp (measurable_subtypeVal.comp measurable_realize)
  apply (ae_map_iff measurable_subtypeVal.aemeasurable (measurableSet_eq_fun hm hf)).mpr
  exact ae_of_all _ fun q => by simp

theorem realization_indicator (hp : FieldLaw P) {B : Set Field} (hb : MeasurableSet B) :
    (realize ⁻¹' ((Subtype.val : SobolevField → Field) ⁻¹' B)).indicator (fun _ => (1:ℝ))
      =ᵐ[P.toMeasure] B.indicator (fun _ => (1:ℝ)) := by
  have h := realize_ae hp (F := B.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hb)
  filter_upwards [h] with X hX
  simpa only [Set.indicator,mem_preimage] using hX

/-- Conditional distribution of a whole Sobolev field given its trace.
This single kernel can be used for all restrictions. -/
def given (P : State) (γ : TraceMap) : Kernel Trace SobolevField :=
  condDistrib realize γ P.toMeasure

theorem given_markov (P : State) (γ : TraceMap) : IsMarkovKernel (given P γ) := by
  unfold given
  infer_instance

theorem given_integral (hp : FieldLaw P) (hγ : Measurable γ)
    {F : Field → ℝ} (hf : Measurable F) (hi : Integrable F P.toMeasure) :
    (fun X => ∫ q, F q.val ∂given P γ (γ X)) =ᵐ[P.toMeasure]
      P.toMeasure[F | traceSigma γ] := by
  have he := realize_ae hp hf
  have hm : Measurable (fun q : SobolevField => F q.val) := hf.comp measurable_subtypeVal
  exact (condExp_ae_eq_integral_condDistrib (μ := P.toMeasure) hγ
    measurable_realize.aemeasurable hm.stronglyMeasurable (hi.congr he.symm)).symm.trans
      (condExp_congr_ae he)

/-- The same supported kernel evaluates any integrable interior prediction. -/
theorem restrict_integral (hp : FieldLaw P) (D : Set Space) (hγ : Measurable γ)
    {g : Inside D → ℝ} (hg : Measurable g)
    (hi : Integrable (fun X => g (observe D X)) P.toMeasure) :
    (fun X => ∫ x, g x ∂restrict D (given P γ) (γ X)) =ᵐ[P.toMeasure]
      P.toMeasure[(fun X => g (observe D X)) | traceSigma γ] := by
  have hf : Measurable (fun X => g (observe D X)) := hg.comp (measurable_observe D)
  refine EventuallyEq.trans ?_ (given_integral hp hγ hf hi)
  refine ae_of_all _ fun X => ?_
  change (∫ x, g x ∂restrict D (given P γ) (γ X)) = _
  rw [restrict_apply,integral_map (observe_meas D).aemeasurable hg.aestronglyMeasurable]

theorem given_event (hp : FieldLaw P) (hγ : Measurable γ)
    {B : Set Field} (hb : MeasurableSet B) :
    (fun X => (given P γ (γ X)).real ((Subtype.val : SobolevField → Field) ⁻¹' B))
      =ᵐ[P.toMeasure] P.toMeasure[B.indicator (fun _ => (1:ℝ)) | traceSigma γ] := by
  exact (condDistrib_ae_eq_condExp (μ := P.toMeasure) hγ measurable_realize
    (measurable_subtypeVal hb)).trans (condExp_congr_ae (realization_indicator hp hb))

theorem restrict_event (hp : FieldLaw P) (D : Set Space) (hγ : Measurable γ)
    (A : Set (Inside D)) (ha : MeasurableSet A) :
    (fun X => (restrict D (given P γ) (γ X)).real A) =ᵐ[P.toMeasure]
      P.toMeasure[(observe D ⁻¹' A).indicator (fun _ => (1:ℝ)) | traceSigma γ] := by
  refine EventuallyEq.trans ?_ (given_event hp hγ (measurable_observe D ha))
  refine ae_of_all _ fun X => ?_
  change (restrict D (given P γ) (γ X)).real A = _
  rw [restrict_apply,measureReal_def,Measure.map_apply (observe_meas D) ha]
  rfl

/-- Section 5, existence of the reference kernel given the trace.
The event identity conditions on the trace sigma algebra. Every row
of the kernel is the restriction of a law on actual distributions. -/
theorem exists_kernel (hp : FieldLaw P) (D : Set Space) (hγ : Measurable γ) :
    ∃ k : InteriorKernel D, IsMarkovKernel k ∧
      (∀ t, ∃ ν : ProbabilityMeasure SobolevField,
        (ν : Measure SobolevField).map (fun X => observe D X.val) = k t) ∧
      ∀ A : Set (Inside D), MeasurableSet A →
        (fun X => (k (γ X)).real A) =ᵐ[(P : Measure Field)]
          (P : Measure Field)[(observe D ⁻¹' A).indicator (fun _ => (1:ℝ)) | traceSigma γ] := by
  have := given_markov P γ
  exact ⟨restrict D (given P γ),restrict_markov D _,restrict_supported D _,
    restrict_event hp D hγ⟩

end QuarticField.TraceKernel
end
