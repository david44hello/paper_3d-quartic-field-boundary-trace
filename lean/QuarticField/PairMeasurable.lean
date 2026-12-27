-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TranslateTest

@[expose] public section
noncomputable section
open MeasureTheory
namespace QuarticField

/-- Joint measurability of a translated smear on displacement and field.
Continuity in the displacement holds on the Sobolev field space. -/
theorem measurable_smear_translation (g : Test) :
    Measurable (fun p : Space × SobolevField => p.2.val (translateTest p.1 g)) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun z (X : SobolevField) => X.val (translateTest z g))
    (fun X => continuous_smear_translation X g)
    (fun z => (measurable_pi_apply (translateTest z g)).comp measurable_subtypeVal)

/-- Pull back each fixed-displacement integral to genuine distributions,
then integrate the jointly measurable product in the field variable.
No moment bound is needed for measurability of the integral. -/
theorem pair_measurable {P : State} (hp : FieldLaw P) (f g : Test) :
    Measurable (pair P f g) := by
  obtain ⟨ν, rfl⟩ := hp
  let H (z : Space) (X : SobolevField) := X.val f * X.val (translateTest z g)
  have hm : Measurable (Function.uncurry H) :=
    ((measurable_pi_apply f).comp (measurable_subtypeVal.comp measurable_snd)).mul
      (measurable_smear_translation g)
  have he : pair (ν.map Subtype.val) f g = fun z => ∫ X, H z X ∂ν.toMeasure := by
    funext z
    rw [pair, ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_subtypeVal.aemeasurable
      ((measurable_pi_apply f).mul (measurable_pi_apply (translateTest z g))).aestronglyMeasurable
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end QuarticField
end
