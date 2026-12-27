-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.DensityPass

open scoped ENNReal NNReal BoundedContinuousFunction symmDiff

/-! ### Two comparison principles for finite measures -/

/-- On a metrizable space, comparing integrals of continuous functions with
values in [0,1] is enough to compare two finite Borel measures. -/
theorem le_of_continuous {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0}
    (h : ∀ g : E →ᵇ ℝ≥0, (∀ x, g x ≤ 1) →
      ∫ x, (g x : ℝ) ∂μ ≤ C * ∫ x, (g x : ℝ) ∂ν) : μ ≤ C • ν := by
  have closed (K : Set E) (hK : IsClosed K) : μ K ≤ C * ν K := by
    refine le_of_tendsto_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ)
      (ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν)
        (Or.inr ENNReal.coe_ne_top)) (Eventually.of_forall fun n => ?_)
    have hn := h (hK.apprSeq n) (HasOuterApproxClosed.apprSeq_apply_le_one hK n)
    rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
      ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
      ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul] at hn
    exact (ENNReal.toReal_le_toReal
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal μ _).ne
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (BoundedContinuousFunction.lintegral_lt_top_of_nnreal ν _).ne)).mp hn
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.coe_nnreal_smul_apply, hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A)]
  exact iSup₂_le fun K hs => iSup_le fun hK =>
    (closed K hK).trans (mul_le_mul_right (measure_mono hs) _)

/-- Domination on a generating ring of sets extends to the sigma algebra. -/
theorem le_of_ring {Ω : Type*} {m : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0} {S : Set (Set Ω)}
    (hS : IsSetRing S) (hu : univ ∈ S) (hg : m = MeasurableSpace.generateFrom S)
    (h : ∀ A ∈ S, μ A ≤ C * ν A) : μ ≤ C • ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.coe_nnreal_smul_apply]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let δ : ℝ≥0 := ε / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have sum : C * δ + δ = ε := by unfold δ; field_simp
  obtain ⟨T, hT, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ + ν) hS ⟨{univ}, countable_singleton _, by simpa using hu, by simp⟩ hg hA
    (ENNReal.coe_pos.mpr hδ)
  rw [add_apply] at hd
  have hμ : μ (T ∆ A) ≤ δ := le_self_add.trans hd.le
  have hν : ν (T ∆ A) ≤ δ := le_add_self.trans hd.le
  have h1 : A ⊆ T ∪ T ∆ A := fun x hx => by
    by_cases ht : x ∈ T <;> simp [ht, hx]
  have h2 : T ⊆ A ∪ T ∆ A := fun x hx => by
    by_cases ht : x ∈ A <;> simp [ht, hx]
  calc μ A ≤ μ T + μ (T ∆ A) := (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ C * (ν A + δ) + δ := by
      refine add_le_add ((h T hT).trans ?_) hμ
      gcongr
      exact (measure_mono h2).trans ((measure_union_le _ _).trans (by gcongr))
    _ = C * ν A + ((C * δ + δ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
    _ = C * ν A + ε := by rw [sum]

/-- For laws on a product of real lines over an arbitrary index set,
domination of every finite marginal gives domination of the full laws. -/
theorem le_of_finite {ι : Type*} {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℝ≥0}
    (h : ∀ s : Finset ι, μ.map s.restrict ≤ C • ν.map s.restrict) : μ ≤ C • ν := by
  refine le_of_ring isSetRing_measurableCylinders (univ_mem_measurableCylinders _)
    generateFrom_measurableCylinders.symm fun A hA => ?_
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
  have hs := h s B
  rw [Measure.coe_nnreal_smul_apply, Measure.map_apply (Finset.measurable_restrict s) hB,
    Measure.map_apply (Finset.measurable_restrict s) hB] at hs
  exact hs

/-! ### Finite coordinates are continuous local observables -/

variable {U : Set Space}

/-- A bounded continuous function of finitely many tests in U. -/
def cylinderTest (s : Finset ↥(regionTests U)) (g : (↥s → ℝ) →ᵇ ℝ≥0) (Y : Inside U) : ℝ :=
  g (s.restrict Y)

theorem cylinderTest_measurable (s : Finset ↥(regionTests U)) (g : (↥s → ℝ) →ᵇ ℝ≥0) :
    Measurable (cylinderTest s g) :=
  (NNReal.continuous_coe.comp g.continuous).measurable.comp (Finset.measurable_restrict s)

theorem cylinderTest_observable (s : Finset ↥(regionTests U)) {g : (↥s → ℝ) →ᵇ ℝ≥0}
    (hg : ∀ x, g x ≤ 1) : ContinuousObservable (fun X => cylinderTest s g (observe U X)) := by
  refine ⟨(cylinderTest_measurable s g).comp (measurable_observe U), ⟨1, fun X => ?_⟩, ?_⟩
  · change |((g (s.restrict (observe U X)) : ℝ≥0) : ℝ)| ≤ 1
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hg _
  · intro X Y hx hy h
    exact ((NNReal.continuous_coe.comp g.continuous).tendsto _).comp
      (tendsto_pi_nhds.mpr fun i => LocalConvergence.test h hx hy i.val.val)

/-! ### Passage to the limit -/

variable {P Q : ℕ → State} {p q : State} {C : ℝ≥0}

/-- The comparison is only needed for continuous functions of finitely many tests. -/
theorem marginal_le_of_cylinders (hp : LocalWeak P p) (hq : LocalWeak Q q)
    (h : ∀ (s : Finset ↥(regionTests U)) (g : (↥s → ℝ) →ᵇ ℝ≥0), (∀ x, g x ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∫ X, cylinderTest s g (observe U X) ∂(P n : Measure Field) ≤
          C * ∫ X, cylinderTest s g (observe U X) ∂(Q n : Measure Field) + ε) :
    marginal p U ≤ C • marginal q U := by
  have hm := measurable_observe U
  unfold marginal
  refine le_of_finite fun s => le_of_continuous fun g hg => ?_
  have hr := Finset.measurable_restrict (X := fun _ : ↥(regionTests U) => ℝ) s
  have hc : Measurable (fun x : ↥s → ℝ => (g x : ℝ)) :=
    (NNReal.continuous_coe.comp g.continuous).measurable
  have read (R : State) :
      ∫ x, (g x : ℝ) ∂((R : Measure Field).map (observe U)).map s.restrict =
        ∫ X, cylinderTest s g (observe U X) ∂(R : Measure Field) :=
    (integral_map hr.aemeasurable hc.aestronglyMeasurable).trans
      (integral_map hm.aemeasurable (cylinderTest_measurable s g).aestronglyMeasurable)
  rw [read p, read q]
  have ho := cylinderTest_observable s hg
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto_of_tendsto (hp.2.2 _ ho) (((hq.2.2 _ ho).const_mul (C : ℝ)).add_const ε)
      (h s g hg ε hε)

/-- S23, local density transfer. An asymptotic comparison of local
expectations of measurable functions with values in [0,1] passes to local
weak limits as domination of the restricted laws, with the same constant. -/
theorem marginal_le (_ho : IsOpen U) (_hb : Bornology.IsBounded U)
    (hp : LocalWeak P p) (hq : LocalWeak Q q)
    (h : ∀ F : Inside U → ℝ, Measurable F → (∀ Y, F Y ∈ Icc (0 : ℝ) 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∫ X, F (observe U X) ∂(P n : Measure Field) ≤
          C * ∫ X, F (observe U X) ∂(Q n : Measure Field) + ε) :
    marginal p U ≤ C • marginal q U :=
  marginal_le_of_cylinders hp hq fun s g hg =>
    h _ (cylinderTest_measurable s g) fun _ => ⟨NNReal.coe_nonneg _, by exact_mod_cast hg _⟩

end QuarticField.DensityPass
