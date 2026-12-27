-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedCompact
public import QuarticField.GibbsCompact

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Inputs Threshold

theorem LocalWeak.unique {Q : ℕ → State} {P T : State}
    (hp : LocalWeak Q P) (ht : LocalWeak Q T) : P = T := by
  exact Orthants.antisymm hp.1 ht.1
    (Below.iff_expectation.mpr fun _ hf => (tendsto_nhds_unique (hp.cylinder hf) (ht.cylinder hf)).le)
    (Below.iff_expectation.mpr fun _ hf => (tendsto_nhds_unique (ht.cylinder hf) (hp.cylinder hf)).le)

theorem Reference.unique {p : Parameters} {s : ℕ} {P T : State}
    (hp : Reference p s P) (ht : Reference p s T) : P = T := hp.2.unique ht.2

theorem References.cofinal {p : Parameters} (h : References p) :
    ∃ N : ℕ, ∀ s ≥ N, (∃ j : ℕ, side s = 2 ^ j) → ∃! T, Reference p s T := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨refIndex k,?_⟩
  rintro s hs ⟨j,hj⟩
  cases j with
  | zero => unfold side at hj; simp only [pow_zero] at hj; omega
  | succ j =>
    have eq : s = refIndex j := by
      have hr : side (refIndex j) = 2^(j+1) := by exact_mod_cast ref_side j
      rw [← hr] at hj
      unfold side at hj
      omega
    subst s
    have hkj : k ≤ j := by
      have hh : (2:ℕ)^(k+1) ≤ 2^(j+1) := by
        have h : side (refIndex k) ≤ side (refIndex j) := by unfold side; omega
        have ht : (side (refIndex k) : ℝ) ≤ side (refIndex j) := by exact_mod_cast h
        rw [ref_side,ref_side] at ht
        exact_mod_cast ht
      exact Nat.le_of_succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)
    obtain ⟨P,hp⟩ := hk j hkj
    exact ⟨P,hp,fun _ hQ => hQ.unique hp⟩

namespace ReferencePair

variable {p : Parameters}

/-- Proposition 3.2, reference tori and the exact tilt. The fixed-mass
subsequence construction uses finite approximations by point evaluations
in the dual norm of the local Sobolev patches. -/
theorem reference_tilt (bd : Bound p) (chart : ChartMoments p) (pw : SmoothModes p) :
    ∀ᶠ j in atTop, ∃ Q T, Reference (FieldTilt.zero p) (refIndex j) Q ∧
      Reference p (refIndex j) T ∧
      T.toMeasure = Q.toMeasure.tilted (FieldTilt.linear p.field (refIndex j)) := by
  have tight := Patch.subsequence_limits bd
  exact FieldTilt.references bd chart tight.precompact (large_mass pw tight)

theorem reference_laws (bd : Bound p) (chart : ChartMoments p) (pw : SmoothModes p) :
    References p := by
  filter_upwards [reference_tilt bd chart pw] with j hj
  obtain ⟨_,T,_,hT,_⟩ := hj
  exact ⟨T,hT⟩

/-- The threshold for the dyadic side can be taken before choosing the
mass or the constant external field. -/
theorem all_parameters (bd : Bound p) (chart : ChartMoments p) (pw : SmoothModes p) :
    ∀ᶠ j in atTop, ∀ m h : ℝ, ∃ Q T,
      Reference {p with mass := m, field := 0} (refIndex j) Q ∧
      Reference {p with mass := m, field := h} (refIndex j) T ∧
      T.toMeasure = Q.toMeasure.tilted (FieldTilt.linear h (refIndex j)) := by
  have tight := Patch.subsequence_limits bd
  filter_upwards [large_mass pw tight] with j hj
  obtain ⟨u,v,huv,hi⟩ := hj
  intro m h
  let P := fun n => torusState {p with mass := m, field := 0} n (refIndex j)
  obtain ⟨Q,σ,hσ,hQ⟩ := tight m (refIndex j) id strictMono_id
  have full : LocalWeak P Q := by
    refine ⟨hQ.1,fun _ => Evaluation.torus_law _ _ _,?_⟩
    intro F hf
    obtain ⟨z,hz⟩ := continue_signed bd _ F hf huv hi m
    have he := tendsto_nhds_unique (hz.comp hσ.tendsto_atTop) (hQ.2.2 F hf)
    rw [← he]
    exact hz
  obtain ⟨T,he,ht⟩ := FieldTilt.at_field {p with mass := m, field := h} chart full
  have hs : side (refIndex j) = 2^(j+1) := by exact_mod_cast ref_side j
  exact ⟨Q,T,⟨⟨j+1,hs⟩,full⟩,⟨⟨j+1,hs⟩,ht⟩,he⟩

/-- Only the finite-mesh and cited estimates enter the existence proof.
No conditional continuum law or continuum tightness is an input. -/
theorem box_exists (bd : Bound p) (chart : ChartMoments p) (pw : SmoothModes p)
    (spin : SpinInequalities) (fixed : Comparison.FixedDistance p) : ∃ P, BoxLimit p P :=
  (Patch.mixture_compact spin fixed (reference_laws bd chart pw)).box.exists_limit

end ReferencePair

end QuarticField
end
