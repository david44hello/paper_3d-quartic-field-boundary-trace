-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinInterpolation
public import QuarticField.CriticalUniqueness
public import QuarticField.DistanceBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open PinOrder Critical ProbabilityTheory

variable {p : Parameters} {K : Specification} {P : State} {F : Field → ℝ}

theorem cylinder_local (hf : IncreasingCylinder F) :
    ∀ᶠ R : ℕ in atTop, Measurable[regionSigma (Metric.ball (0 : Space) (R:ℝ))] F := by
  obtain ⟨k,f,g,_,_,hg,_,rfl⟩ := hf
  choose r hr using fun i => (show IsCompact (tsupport (f i)) from
    (f i).hasCompactSupport).isBounded.subset_closedBall 0
  filter_upwards [eventually_all.mpr (fun i => tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (r i)))] with R hR
  let U := Metric.ball (0 : Space) (R:ℝ)
  have hm : Measurable[regionSigma U] (observe U) := Measurable.of_comap_le le_rfl
  let t (i : Fin k) : ↥(regionTests U) :=
    ⟨f i,(hr i).trans (Metric.closedBall_subset_ball (hR i))⟩
  have hv : Measurable (fun y : Inside U => g (fun i => y (t i))) :=
    hg.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (t i))
  exact hv.comp hm

/-- It suffices to transfer closed intervals of pin expectations to a
single state. A failure of either endpoint inequality would put all
admissible expectations to one side of a fixed gap infinitely often. -/
def PinEnvelope (p : Parameters) (K : Specification) :=
  ∀ P, DLR p K P → ∀ F, IncreasingCylinder F → ∀ᶠ R in atTop,
    ∀ c δ : ℝ, 0 ≤ δ →
    (∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ) → |expectation P F - c| ≤ δ

theorem value_order {n R : ℕ} {η : Pins (cube n R)} (ha : admissible n η)
    (hf : IncreasingCylinder F) (b : Bool) :
    value b (pinnedField p n (cube n R) η) F ≤ value b (fixedBox p n R b) F := by
  cases b
  · exact neg_le_neg (Below.iff_expectation.mp (uncut_order p n (cube n R)
      (η := fixedPins n R false) (ζ := η) (fun i => (abs_le.mp (ha i)).1)) F hf)
  · exact Below.iff_expectation.mp (uncut_order p n (cube n R)
      (η := η) (ζ := fixedPins n R true) (fun i => (abs_le.mp (ha i)).2)) F hf

theorem PinEnvelope.approx (h : PinEnvelope p K) : InteriorApprox p K := by
  refine InteriorApprox.of_upper fun P hp F hf b ε he => ?_
  obtain ⟨M,hM⟩ := bounded hf
  filter_upwards [h P hp F hf] with R hR
  by_contra bad
  have often : ∃ᶠ n in atTop, value b (fixedBox p n R b) F + ε < value b P F := by
    simpa only [Filter.Frequently,not_lt] using bad
  let v := value b P F - ε
  let c := (v-M)/2
  let δ := (v+M)/2
  have bounds : ∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |value b (pinnedField p n (cube n R) η) F - c| ≤ δ := by
    refine often.mono fun n hn η hη => ?_
    have hl := (abs_le.mp (hM b (pinnedField p n (cube n R) η))).1
    have hu := value_order (p := p) hη hf b
    unfold c δ v
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hn]
  obtain ⟨n,hn⟩ := bounds.exists
  have hd := (abs_nonneg _).trans (hn _ (fixed_admissible n R b))
  have hv : |value b P F - c| ≤ δ := by
    cases b
    · simp only [value,Bool.false_eq_true,↓reduceIte,neg_sub_left,abs_neg] at bounds ⊢
      simpa only [sub_neg_eq_add,add_comm c] using
        hR (-c) δ hd (by simpa only [sub_neg_eq_add,add_comm c] using bounds)
    · exact hR c δ hd bounds
  have hu := (abs_le.mp hv).2
  unfold c δ v at hu
  linarith only [hu,he]

end Mesh

end QuarticField
end
