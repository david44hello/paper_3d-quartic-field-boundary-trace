-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TestLaw
public import QuarticField.Separation
public import QuarticField.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
namespace Prediction
open ExteriorTests
open scoped NNReal

variable {P T : State} {γ : TraceMap} {U W D : Set Space} {F G H : Field → ℝ}

def gap (P : State) (F G : Field → ℝ) := ∫ X, |F X - G X| ∂P.toMeasure

def paired (P : State) (F H : Field → ℝ) := ∫ X, F X * H X ∂P.toMeasure

def unit (F : Field → ℝ) := Measurable F ∧ ∀ X, F X ∈ Icc 0 1

theorem unit.norm (h : unit F) (X : Field) : |F X| ≤ 1 :=
  (abs_of_nonneg (h.2 X).1).le.trans (h.2 X).2

theorem unit.int (h : unit F) (P : State) : Integrable F P.toMeasure :=
  Transition.TestBound.integrable ⟨h.1,1,h.norm⟩ _

theorem gap_symm (P : State) (F G : Field → ℝ) : gap P F G = gap P G F := by
  unfold gap
  simp_rw [abs_sub_comm (F _) (G _)]

theorem gap_add (hf : Integrable F P.toMeasure) (hg : Integrable G P.toMeasure)
    (hh : Integrable H P.toMeasure) : gap P F H ≤ gap P F G + gap P G H := by
  unfold gap
  erw [← integral_add (hf.sub hg).abs (hg.sub hh).abs]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun X => abs_sub_le (F X) (G X) (H X))

theorem set_gap {A : Set Field} (hf : Integrable F P.toMeasure)
    (hg : Integrable G P.toMeasure) :
    |(∫ X in A, F X ∂P.toMeasure) - ∫ X in A, G X ∂P.toMeasure| ≤ gap P F G := by
  rw [← integral_sub hf.integrableOn hg.integrableOn,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hf.sub hg).abs (ae_of_all _ fun X => abs_nonneg _))

theorem paired_gap (hf : Integrable F P.toMeasure) (hg : Integrable G P.toMeasure)
    (hh : unit H) : |paired P F H - paired P G H| ≤ gap P F G := by
  have hb : ∀ᵐ X ∂P.toMeasure, ‖H X‖ ≤ 1 :=
    ae_of_all _ fun X => by simpa using hh.norm X
  have hi {f : Field → ℝ} (h : Integrable f P.toMeasure) :
      Integrable (fun X => f X * H X) P.toMeasure := by
    simpa only [mul_comm] using h.bdd_mul hh.1.aestronglyMeasurable hb
  rw [paired,paired,← integral_sub (hi hf) (hi hg),← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.sub hg).abs (ae_of_all _ fun X => ?_)
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh.norm X)

theorem gap_of_events (hm : Measurable γ)
    (hf : Measurable[traceSigma γ] F) (hg : Measurable[traceSigma γ] G)
    (hi : Integrable F P.toMeasure) (hj : Integrable G P.toMeasure)
    {ε : ℝ} (h : ∀ E : Set Field, MeasurableSet[traceSigma γ] E →
      |(∫ X in E, F X ∂P.toMeasure) - ∫ X in E, G X ∂P.toMeasure| ≤ ε) :
    gap P F G ≤ 2*ε := by
  let E := {X | G X ≤ F X}
  have he : MeasurableSet[traceSigma γ] E := measurableSet_le hg hf
  have hE := hm.comap_le _ he
  have plus : (∫ X in E, |F X - G X| ∂P.toMeasure) ≤ ε := by
    have eq : (fun X => |F X - G X|) =ᵐ[P.toMeasure.restrict E] fun X => F X - G X := by
      filter_upwards [ae_restrict_mem hE] with X hx
      exact abs_of_nonneg (sub_nonneg.mpr hx)
    rw [integral_congr_ae eq, integral_sub hi.integrableOn hj.integrableOn]
    exact (abs_le.mp (h _ he)).2
  have minus : (∫ X in Eᶜ, |F X - G X| ∂P.toMeasure) ≤ ε := by
    have eq : (fun X => |F X - G X|) =ᵐ[P.toMeasure.restrict Eᶜ] fun X => G X - F X := by
      filter_upwards [ae_restrict_mem hE.compl] with X hx
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))
    rw [integral_congr_ae eq, integral_sub hj.integrableOn hi.integrableOn,← neg_sub]
    linarith only [(abs_le.mp (h _ he.compl)).1]
  have eq := integral_add_compl hE (hi.sub hj).abs
  unfold gap
  erw [← eq,two_mul]
  exact add_le_add plus minus

/-- The approximation is tested against finite exterior cylinders only.
An event of the trace is also an exterior event after completion. -/
theorem reference_gap (ht : FieldLaw T) (hu : IsOpen U) (hr : ReadFrom T U γ)
    (hm : Measurable γ) (hf : unit F) (hg : unit G) {A : Trace → ℝ}
    (ha : Measurable A) (hi : Integrable (A ∘ γ) T.toMeasure) {ε : ℝ}
    (harg : gap T G (A ∘ γ) ≤ ε)
    (h : ∀ H, Test01 U H → |paired T F H - paired T G H| ≤ ε) :
    gap T (predict (TraceKernel.given T γ) F ∘ γ) G ≤ 5*ε := by
  let K := TraceKernel.given T γ
  have : IsMarkovKernel K := TraceKernel.given_markov T γ
  have hk : Measurable[traceSigma γ] (predict K F ∘ γ) :=
    (predict_meas hf.1).comp (Measurable.of_comap_le le_rfl)
  have hcond : predict K F ∘ γ =ᵐ[T.toMeasure] T.toMeasure[F | traceSigma γ] :=
    TraceKernel.given_integral ht hm hf.1 (hf.int T)
  have hk' := integrable_condExp.congr hcond.symm
  have bound : gap T (predict K F ∘ γ) (A ∘ γ) ≤ 2*(2*ε) := by
    refine gap_of_events hm hk (ha.comp (Measurable.of_comap_le le_rfl)) hk' hi ?_
    intro E he
    rw [integral_congr_ae (ae_restrict_of_ae hcond),setIntegral_condExp hm.comap_le (hf.int T) he]
    have near : |(∫ X in E, F X ∂T.toMeasure) - ∫ X in E, G X ∂T.toMeasure| ≤ ε := by
      obtain ⟨B,hB,eq⟩ := hr.inclusion E he
      rw [Measure.restrict_congr_set eq]
      have a := events ht hu (hf.int T) (hg.int T) (ε := ε)
        (fun H hH => (sub_le_iff_le_add'.mp (abs_le.mp (h H hH)).2)) B hB
      have b := events ht hu (hg.int T) (hf.int T) (ε := ε) (fun H hH => by
        have h' := (abs_le.mp (h H hH)).1
        unfold paired at h'
        linarith) B hB
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine (abs_sub_le _ (∫ X in E, G X ∂T.toMeasure) _).trans ?_
    rw [two_mul]
    exact add_le_add near ((set_gap (hg.int T) hi).trans harg)
  refine (gap_add hk' hi (hg.int T)).trans ?_
  rw [gap_symm T (A ∘ γ) G]
  linarith only [bound,harg]

end Prediction

end QuarticField
end
