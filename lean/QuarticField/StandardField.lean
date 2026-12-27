-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchCompact

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace
open scoped Classical
namespace QuarticField.Patch

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

/-- Measurable coordinates on the field space and their everywhere
defined inverse on compatible profiles. -/
def fieldEquiv : SobolevField ≃ᵐ ↥compatible where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  measurable_toFun := encode_meas
  measurable_invFun := decode_meas

@[simp] theorem fieldEquiv_apply (X : SobolevField) : fieldEquiv X = encode X := rfl

@[simp] theorem fieldEquiv_symm_apply (a : ↥compatible) :
    fieldEquiv.symm a = decode a := rfl

private theorem standard_of_equiv {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace B] [hb : BorelSpace B] [PolishSpace B] (e : A ≃ᵐ B) :
    StandardBorelSpace A := by
  let : TopologicalSpace A := e.toEquiv.topologicalSpace
  refine ⟨⟨inferInstance,⟨?_⟩,e.toEquiv.homeomorph.isClosedEmbedding.polishSpace⟩⟩
  obtain ⟨he⟩ := hb
  exact e.measurableEmbedding.comap_eq.symm.trans
    ((congrArg (MeasurableSpace.comap e) he).trans (borel_comap (f := e)).symm)

/-- Use the Polish topology of the closed compatible subspace only
to witness standard Borelness. The field sigma algebra stays unchanged. -/
scoped instance standardField : StandardBorelSpace SobolevField := by
  have : PolishSpace ↥compatible := closed.polishSpace
  exact standard_of_equiv fieldEquiv

end QuarticField.Patch
end
