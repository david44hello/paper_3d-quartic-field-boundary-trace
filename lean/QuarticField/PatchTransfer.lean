-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.JointLattice

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace CommonTrace
open Infrared
variable {p : Parameters} {s k : ℕ} {W : Set Space}

/-- Fixed-distance comparison transfers errors on a local sequence
of events. The test of the local configuration may vary with the mesh. -/
theorem event_transfer (spin : Inputs.SpinInequalities) (h : Comparison.FixedDistance p)
    (hs : Encloses W s)
    {a : ℕ → ℕ} {D : ℕ → Finset Site} {P : ℕ → State}
    (ha : Exhausts a D) (hp : ∀ j, Mixture p (a j) (D j) (P j))
    {E : ℕ → ℕ → Set (Inside W)} (hm : ∀ r n, MeasurableSet (E r n))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real (observe W ⁻¹' E r n) ≤ ε)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ j in atTop, (P j).toMeasure.real (observe W ⁻¹' E r (a j)) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := Recenter.paired spin h hs
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hbound : C * δ + ε/2 ≤ ε := by
    have hh : 2*(C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  filter_upwards [ht δ hδ] with r hr
  filter_upwards [hc a D P ha hp _ (half_pos he),ha.1.eventually hr] with j hj hsmall
  let A := E r (a j)
  let F := A.indicator (1 : Inside W → ℝ)
  have hf : Measurable F := measurable_one.indicator (hm _ _)
  have hb (x) : F x ∈ Icc 0 1 := by by_cases hh : x ∈ A <;> simp [F,hh]
  have eq (R : State) : Recenter.E W F R = R.toMeasure.real (observe W ⁻¹' A) := by
    rw [← integral_indicator_one (measurable_observe W (hm r (a j)))]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only [F,A,Set.indicator,Set.mem_preimage,
      Pi.one_apply])
  have hh := (hj F hf hb).1
  rw [eq,eq] at hh
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hsmall hC) le_rfl).trans hbound)

/-- A finite family of observations given by measurable functions of
the local field. The approximating tests must eventually lie in W. -/
theorem on_boxes (spin : Inputs.SpinInequalities) (h : Comparison.FixedDistance p)
    (hs : Encloses W s)
    {a : ℕ → ℕ} {D : ℕ → Finset Site} {P : ℕ → State} {Q : State}
    (ha : Exhausts a D) (hp : ∀ j, Mixture p (a j) (D j) (P j))
    (Z : ℕ → Inside W → Fin k → ℝ) (hm : ∀ n, Measurable (Z n))
    (Y : Field → Fin k → ℝ) (hy : Measurable Y) (f : ℕ → Fin k → Test)
    (hf : ∀ i, ∀ᶠ r in atTop, f r i ∈ regionTests W)
    (ht : ∀ i, ∀ d : ℝ, 0 < d → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real {X | d < |Z n (observe W X) i - X (f r i)|} ≤ ε)
    (hl : ∀ i, TendstoInMeasure Q.toMeasure (fun r X => X (f r i)) atTop (fun X => Y X i)) :
    JointTrace.Approximated P Q (fun j => Z (a j) ∘ observe W) Y f := by
  refine ⟨fun j => ((hm (a j)).comp (measurable_observe W)).aemeasurable,
    hy.aemeasurable,?_,hl⟩
  intro i d hd ε he
  let E := fun r n => {u : Inside W | d < |Z n u i - reading W (f r i) u|}
  have hE (r n) : MeasurableSet (E r n) := by
    unfold E
    exact measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp (hm n)).sub (measurable_reading _ _)).abs
  have eq (r) (hr : f r i ∈ regionTests W) (n) :
      observe W ⁻¹' E r n = {X | d < |Z n (observe W X) i - X (f r i)|} := by
    ext X
    simp only [E,mem_preimage,mem_ofPred_eq,reading_observe hr]
  have ht' (δ) (hδ : 0 < δ) : ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real (observe W ⁻¹' E r n) ≤ δ := by
    filter_upwards [hf i,ht i d hd δ hδ] with r hr hu
    filter_upwards [hu] with n hn
    rw [eq r hr]
    exact hn
  filter_upwards [hf i,event_transfer spin h hs ha hp hE ht' ε he] with r hr hu
  filter_upwards [hu] with j hj
  rw [eq r hr] at hj
  exact hj

/-- A common trace from the periodic free-kernel and quadrature
estimates, a zero-field reference and existence of a box limit. -/
theorem shared {K : Set Space} (data : Sampling s K) (hk : IsCompact K)
    (D : Domain) (s₀ : ℕ) (hsu : frontier D.val ⊆ interior K) (hs : Encloses D.val s)
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (he : ∃ P, BoxLimit p P) (hw : Inputs.ChartMoments p)
    (dom : Inputs.GaussianDomination p) (pair : Inputs.PairInequalities)
    {Q : State} (hq : Reference (FieldTilt.zero p) s Q) :
    ∃ γ : TraceMap, SharpTrace D.val (family p D s₀) γ ∧
      ∀ t ≥ s₀, Encloses D.val t → ∀ P, Reference p t P →
        ReadFrom P (periodicExterior t D.val) γ :=
  energy_transfer D s₀ spin fixed he hw hs hq hk hsu (smooth_energy data hk dom pair hw hq)

end CommonTrace

end QuarticField
end
