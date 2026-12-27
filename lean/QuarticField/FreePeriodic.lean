-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BoundedTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Critical Infrared
variable {s n : ℕ} {x y : Site}

theorem kernel_eq (n s : ℕ) (x y : Site) :
    freePair n s (wrap n s x) (wrap n s y) = lattice n s (x-y) :=
  periodize n s x y

/-- The two bounds for the periodic inverse on all shortest
representatives, and uniform convergence away from the diagonal. -/
theorem periodic_free (h : LineEstimate) (s : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : Site), ‖point n (x-y)‖ ≤ (side s:ℝ)/2 →
      let F := freePair n s (wrap n s x) (wrap n s y)
      0 ≤ F - green n (x-y) ∧ F - green n (x-y) ≤ C ∧
      0 ≤ F ∧ F ≤ C / (‖point n (x-y)‖ + mesh n)) ∧
    (∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ n in atTop,
      ∀ x y : Site, r ≤ ‖point n (x-y)‖ → ‖point n (x-y)‖ ≤ (side s:ℝ)/2 →
        |freePair n s (wrap n s x) (wrap n s y) - periodized s (point n (x-y))| ≤ ε) := by
  obtain ⟨A,hA,ha⟩ := principal (integrated h) copies
  obtain ⟨B,hB,hb⟩ := lattice_bound (integrated h) copies s
  constructor
  · refine ⟨A+B+1,by positivity,fun n x y hs => ?_⟩
    rw [kernel_eq]
    obtain ⟨hlo,hhi⟩ := ha n s (x-y) hs
    have hpos := (Free.nonnegative n (x-y)).trans (sub_nonneg.mp hlo)
    refine ⟨hlo,hhi.trans (by linarith),hpos,?_⟩
    apply (le_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) (mesh_pos n))).mpr
    have h1 := hb n (x-y) hs
    rw [abs_of_nonneg hpos] at h1
    linarith
  · intro r ε hr he
    filter_upwards [uniform (integrated h) s hr he] with n hn
    intro x y hx hy
    rw [kernel_eq]
    exact hn (x-y) hx hy

end Heat

open Inputs
/-- Remaining obligations stated directly against all three claims. -/
theorem from_identification
    (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p) (hm : ∀ p, InteriorMean p)
    (heat : Heat.LineEstimate) (identify : ∀ p, PhaseInputs.Identification p)
    (localize : ∀ p K, CommonLaws p K → SoftOrder.LocalizedTests p K) : MainResults := by
  intro p
  have h := inputs p
  obtain ⟨K,hK⟩ := h.specification (h.interior_laws heat (identify p))
  exact ⟨K,h.bounded_of_common (ghs p) (hm p) hK,h.phase_of_common hK,
    h.unbounded_of_common hK (localize p K hK)⟩

end QuarticField
end
