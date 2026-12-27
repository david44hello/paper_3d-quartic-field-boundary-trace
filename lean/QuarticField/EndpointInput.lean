-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutExpectation
public import QuarticField.CommonMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open PinOrder
namespace Mesh
variable {p : Parameters} {K : Specification}

/-- Fixed-cube part of the converse in Proposition 5.1, needed only one
increasing test at a time. The same cube is used for the inner tail. -/
def InteriorApprox (p : Parameters) (K : Specification) : Prop :=
  ∀ P, DLR p K P → ∀ F, IncreasingCylinder F → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∃ ν : ProbabilityMeasure (Pins (cube n R)),
      (∀ᵐ η ∂ν.toMeasure, admissible n η) ∧
      Integrable (fun η => expectation (pinnedField p n (cube n R) η) F) ν.toMeasure ∧
      |expectation P F - ∫ η, expectation (pinnedField p n (cube n R) η) F ∂ν.toMeasure| ≤ ε

/-- The sequential tightness and limit membership from the earlier
sections, restricted to deterministic extreme pin choices. -/
def Clusters (p : Parameters) (K : Specification) : Prop :=
  ∀ (n r : ℕ → ℕ), Tendsto n atTop atTop → Tendsto r atTop atTop →
    ∀ b : Bool, ∃ Q, DLR p K Q ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      LocalWeak (fun j => fixedBox p (n (σ j)) (r (σ j)) b) Q

/-- Use a common direction for the upper and lower endpoints. -/
def value (b : Bool) (P : State) (F : Field → ℝ) :=
  if b then expectation P F else -expectation P F

theorem bounded {F : Field → ℝ} (hf : IncreasingCylinder F) :
    ∃ M : ℝ, ∀ b P, |value b P F| ≤ M := by
  obtain ⟨M,_,hM⟩ := hf.bound
  refine ⟨M, ?_⟩
  intro b P
  have h := norm_integral_le_of_norm_le (μ := P.toMeasure) (integrable_const M)
    (f := F) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  cases b <;> simpa [value, expectation, Real.norm_eq_abs] using h

theorem value_limit {P : ℕ → State} {Q : State} (h : LocalWeak P Q)
    (b : Bool) {F : Field → ℝ} (hf : IncreasingCylinder F) :
    Tendsto (fun j => value b (P j) F) atTop (𝓝 (value b Q F)) := by
  cases b
  · exact (h.cylinder hf).neg
  · exact h.cylinder hf

theorem InteriorApprox.upper (h : InteriorApprox p K)
    {P : State} (hp : DLR p K P) {F : Field → ℝ} (hf : IncreasingCylinder F)
    (b : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, value b P F ≤ value b (fixedBox p n R b) F + ε := by
  filter_upwards [h P hp F hf ε he] with R hR
  filter_upwards [hR] with n hn
  obtain ⟨ν,ha,hi,hε⟩ := hn
  let V := fun η => expectation (pinnedField p n (cube n R) η) F
  cases b
  · have hle : ∀ᵐ η ∂ν.toMeasure, expectation (fixedBox p n R false) F ≤ V η := by
      filter_upwards [ha] with η hη
      exact Below.iff_expectation.mp (uncut_order p n (cube n R)
        (η := fixedPins n R false) (ζ := η) (fun x => (abs_le.mp (hη x)).1)) F hf
    have ht := integral_mono_ae (integrable_const _) hi hle
    rw [integral_const, probReal_univ, one_smul] at ht
    simp only [value, Bool.false_eq_true, ↓reduceIte]
    linarith only [ht, (abs_le.mp hε).1]
  · have hle : ∀ᵐ η ∂ν.toMeasure, V η ≤ expectation (fixedBox p n R true) F := by
      filter_upwards [ha] with η hη
      exact Below.iff_expectation.mp (uncut_order p n (cube n R)
        (η := η) (ζ := fixedPins n R true) (fun x => (abs_le.mp (hη x)).2)) F hf
    have ht := integral_mono_ae hi (integrable_const _) hle
    rw [integral_const, probReal_univ, one_smul] at ht
    simp only [value, ↓reduceIte]
    linarith only [ht, (abs_le.mp hε).2]

theorem fixed_cut (p : Parameters) (spin : Inputs.SpinInequalities)
    {F : Field → ℝ} (hf : IncreasingCylinder F) (R : ℕ) (b : Bool)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, |value b (fixedBox p n R b) F - value b (boxes p n R b) F| < ε := by
  obtain ⟨M, hn, hM⟩ := hf.bound
  have ht : Tendsto (fun n => cost p n R b) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [cost_small p spin R δ hδ] with n h
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nn p n R b)] using h b
  have ha : Tendsto (fun n => 2*M * cost p n R b) atTop (𝓝 0) := by
    simpa using ht.const_mul (2*M)
  filter_upwards [ha.eventually (gt_mem_nhds he)] with n hn'
  have hb := (PinOrder.bound p n R b F (PinOrder.meas hf) hM).trans_lt hn'
  cases b
  · simpa only [value, Bool.false_eq_true, ↓reduceIte, neg_sub_neg, abs_sub_comm] using hb
  · exact hb

end Mesh

end QuarticField
end
