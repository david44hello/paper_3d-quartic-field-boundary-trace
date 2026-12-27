-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ComparePrediction
public import QuarticField.BoundedTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
namespace Prediction
open ExteriorTests CommonTrace
open scoped NNReal

variable {P T : State} {γ : TraceMap} {U W : Set Space} {D : Domain} {F : Field → ℝ}
  {p : Parameters} {s t N : ℕ} {v : ℕ → Field → ℝ} {a : ℕ → ℕ} {L : ℕ → State}

/-- On a fixed reference torus, a continuous bulk observable local to
the given neighborhood approximates the layer predictor on fine meshes
and a measurable trace variable in the limit. -/
def Approx (p : Parameters) (s : ℕ) (T : State) (D : Domain) (γ : TraceMap)
    (v : ℕ → Field → ℝ) : Prop :=
  ∀ W : Set Space, IsOpen W → frontier D.val ⊆ W → ∀ ε : ℝ, 0 < ε →
    ∃ (G : Field → ℝ) (A : Trace → ℝ), ContinuousObservable G ∧ unit G ∧
      Measurable[regionSigma W] G ∧ Measurable A ∧ Integrable (A ∘ γ) T.toMeasure ∧
      gap T G (A ∘ γ) ≤ ε ∧ ∀ᶠ n in atTop, gap (torusState p n s) (v n) G ≤ ε

/-- Eventual unit bounds and localization near the layer,
with tested screening identities on tori and exhausting boxes. -/
structure LayerMean (p : Parameters) (D : Domain) (F : Field → ℝ)
    (v : ℕ → Field → ℝ) : Prop where
  bound : ∀ᶠ n in atTop, unit (v n)
  nearby : ∀ W : Set Space, IsOpen W → frontier D.val ⊆ W →
    ∀ᶠ n in atTop, Measurable[regionSigma W] (v n)
  torus : ∀ t, Encloses D.val t →
    Screens (fun n => torusState p n t) (periodicExterior t D.val) F v
  boxes : ∀ (a : ℕ → ℕ) (B : ℕ → Finset Site) (L : ℕ → State), Exhausts a B →
    (∀ j, Mixture p (a j) (B j) (L j)) → Screens L (exterior D.val) F (v ∘ a)

theorem finite_transfer {C : ℝ} (hc : 0 ≤ C)
    (cmp : ComparisonAt L (fun j => torusState p (a j) s) W C) (ha : Tendsto a atTop atTop)
    (hm : LayerMean p D F v) (hw : IsOpen W) (hs : frontier D.val ⊆ W)
    {G : Field → ℝ} (hg : unit G) (hG : Measurable[regionSigma W] G)
    {ε : ℝ} (he : 0 < ε) (h : ∀ᶠ n in atTop, gap (torusState p n s) (v n) G ≤ ε) :
    ∀ᶠ j in atTop, gap (L j) ((v ∘ a) j) G ≤ C * ε + ε := by
  filter_upwards [cmp ε he, ha.eventually h, ha.eventually hm.bound,
    ha.eventually (hm.nearby W hw hs)] with j hj hε hunit hloc
  obtain ⟨f,hf,hb,eq⟩ := read_error hunit hg hloc hG
  have h' := hj f hf hb
  rw [eq,eq] at h'
  exact h'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hε hc) _)

/-- A simultaneous approximation replaces the two successive limits of
Section 5. Local comparison is applied at a fixed neighbourhood before
the prediction tolerance is sent to zero. -/
theorem transfer {family' : Set State} (hγ : SharpTrace D.val family' γ)
    (hp : P ∈ family') (ht : T ∈ family') (ref : Reference p s T) (enc : Encloses D.val s)
    (hw : IsOpen W) (hs : frontier D.val ⊆ W) {c : ℝ≥0}
    (hle : marginal P W ≤ c • marginal T W)
    {C : ℝ} (hc : 0 ≤ C) (cmp : ComparisonAt L (fun j => torusState p (a j) s) W C)
    (ha : Tendsto a atTop atTop) (hl : LocalWeak L P) (hf : ContinuousObservable F)
    (hf' : unit F) (hm : LayerMean p D F v) (screen : Screens L U F (v ∘ a))
    (approx : Approx p s T D γ v) {H : Field → ℝ} (hh : Test01 U H) :
    paired P F H = paired P (predict (TraceKernel.given T γ) F ∘ γ) H := by
  let K := TraceKernel.given T γ
  have : IsMarkovKernel K := TraceKernel.given_markov T γ
  have hmeas : Measurable (predict K F) := predict_meas hf'.1
  have hb : ∀ t, |predict K F t| ≤ 1 := predict_bound hf'.norm
  have hi : Integrable (predict K F ∘ γ) P.toMeasure :=
    Transition.TestBound.integrable ⟨hmeas.comp hγ.1,1,fun X => hb _⟩ _
  have hε (ε : ℝ) (he : 0 < ε) :
      |paired P F H - paired P (predict K F ∘ γ) H| ≤ (C + 1 + 5*c) * ε := by
    obtain ⟨G,A,hg,hg',hloc,ham,hint,near,mesh⟩ := approx W hw hs ε he
    have e := finite_transfer hc cmp ha hm hw hs hg' hloc he mesh
    have e₁ := limit_error hl hf hg hg' (ha.eventually hm.bound) screen e H hh
    have e₂ := reference_gap ref.2.1 (periodic_open D s) (read_periodic hγ ht enc)
      hγ.1 hf' hg' ham hint near
      (limit_error ref.2 hf hg hg' hm.bound (hm.torus s enc) mesh)
    have e₃ := (compare_gap hγ hp ht hw hs hle hmeas hb hloc hg').trans
      (mul_le_mul_of_nonneg_left e₂ c.coe_nonneg)
    have e₄ := (paired_gap hi (hg'.int P) hh.basic).trans e₃
    rw [abs_sub_comm] at e₄
    refine (abs_sub_le _ (paired P G H) _).trans ((add_le_add e₁ e₄).trans ?_)
    exact le_of_eq (by ring)
  have hz := ge_of_tendsto (f := fun ε : ℝ => (C + 1 + 5*c) * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id |>.tendsto 0)
      (s := Ioi 0)) (eventually_mem_nhdsWithin.mono hε)
  simp only [Pi.mul_apply,id_eq,mul_zero,abs_nonpos_iff,sub_eq_zero] at hz
  exact hz

end Prediction

end QuarticField
end
