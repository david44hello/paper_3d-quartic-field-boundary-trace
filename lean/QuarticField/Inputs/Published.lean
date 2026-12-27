-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Threshold

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Inputs
open Threshold

/-- Griffiths comparison for the uncut, zero-field two-point functions
when all quadratic site penalties are increased together. -/
def PairComparison (p : Parameters) : Prop :=
  ∀ (n s : ℕ) (x : Torus n s), Antitone (fun m : ℝ =>
    ∫ φ, φ 0 * φ x ∂(periodic {p with mass := m, field := 0} n s).toMeasure)

theorem susceptibility_antitone {p : Parameters} (h : PairComparison p)
    (n s : ℕ) : Antitone (fun m => chi p m n s) := by
  intro a b hab
  unfold chi susceptibility
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h n s i hab)
    (pow_nonneg (mesh_pos _).le _)

/-- Conversion of the quartic coupling and mass conventions. -/
theorem normalization (p : Parameters) (n : ℕ) :
    zhaoTerm (4*p.coupling) 1 n = counterterm n p.coupling := by
  unfold counterterm zhaoTerm
  change -3 * (4*p.coupling) * green n 0 +
    6 * (4*p.coupling)^2 * (mesh n^3 * ∑' x : Site, green n x^3) = _
  ring

theorem CriticalWindow.bounded {p : Parameters} (h : CriticalWindow p) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |adjusted p n| ≤ M := by
  obtain ⟨v, M, b, _, hb, hl⟩ := h.2
  refine ⟨M + |b| + 2, ?_⟩
  filter_upwards [hb, hl.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn hc
  rw [Real.dist_eq, normalization] at hc
  unfold adjusted
  rw [abs_le] at hn ⊢
  rw [abs_lt] at hc
  constructor <;> linarith [le_abs_self b, neg_le_abs b]

theorem mass_offset (p : Parameters) (m : ℝ) (n : ℕ) :
    ({p with mass := m} : Parameters).bare n - bareCritical p n = m - adjusted p n := by
  simp only [Parameters.bare, adjusted]
  ring

theorem ZhaoEstimates.hot_cold {p : Parameters} (h : ZhaoEstimates p) :
    hotCold p (adjusted p) := by
  intro m τ ht
  obtain ⟨M, hm⟩ := h.1.bounded
  obtain ⟨c, C, hc, hwin⟩ := h.2.1 (|m| + |M| + 1) τ (by positivity) ht
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hwin] with j hj
  filter_upwards [hj, hm] with n hn hM
  exact hn m ((abs_sub _ _).trans (by linarith [le_abs_self M]))

end Inputs

end QuarticField
end
