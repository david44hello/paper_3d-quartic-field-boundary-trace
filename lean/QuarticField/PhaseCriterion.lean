-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Average
public import QuarticField.Inputs.Published

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Threshold
open Inputs PeriodicMass

/-- Equation (7.9) with a mesh error at each fixed large radius. -/
def innerCube (p : Parameters) : Prop :=
  ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ s, 8*R ≤ side s →
      spatialSecond p (adjusted p n) n s ≤ C / R + err n

theorem innerCube.small {p : Parameters} (h : innerCube p) : smallMean p (adjusted p) := by
  obtain ⟨C, hc⟩ := h
  intro ε hε
  obtain ⟨R, ⟨err, he, hi⟩, hR⟩ := (hc.and ((tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨4 * R, ?_⟩
  filter_upwards [hi, he.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  intro s hs
  exact (hn s (by unfold side; omega)).trans (by linarith)

/-- The susceptibility part of Theorem 7.1, conditional on the three
fixed-torus estimates, the finite-side bound and the inner-cube bound.
Zhao estimates and the zero-field Griffiths comparison are named separately.
In particular, a per-side mesh cutoff in (3.1) does not become a uniform
cutoff by assumption. -/
theorem criterion {p : Parameters}
    (hz : ZhaoEstimates p) (hg : PairComparison p)
    (hlim : fixedLimits p) (hfin : finiteSides p) (hinner : innerCube p)
    (hdiag : ∀ a, ∀ᶠ j in atTop, diagonalBound p (refIndex j) a)
    (hmom : ∀ a, ∀ᶠ j in atTop, fourth p (refIndex j) a) :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
    hotMasses p = Ioi (criticalMass p) ∧ Tendsto (adjusted p) atTop (𝓝 (criticalMass p)) := by
  refine identify hz.1.bounded hlim hz.hot_cold hz.2.2.1 ?_ hz.2.2.2 hinner.small hfin
    (susceptibility_antitone hg) (fun m n s => PeriodicMass.nonneg p s n m)
  intro a ha
  filter_upwards [hdiag a, hmom a] with j hj hm
  exact move_chi p (refIndex j) hj hm ha

theorem critical_limit {p : Parameters} {d : ℕ → ℝ} {a : ℝ}
    (hl : criticalLower p d) (lim : fixedLimits p) (cmp : massComparison p d a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ χ : ℝ,
      Tendsto (fun n => chi p a n (refIndex j)) atTop (𝓝 χ) ∧
      c * (side (refIndex j) : ℝ) * Real.sqrt (side (refIndex j) : ℝ) ≤ χ := by
  obtain ⟨c, hc, h⟩ := hl
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, lim a, cmp] with j hj hlim hcmp
  obtain ⟨v, hv⟩ := hlim
  let L := (side (refIndex j) : ℝ)
  have hL : 0 < L := by unfold L side; positivity
  have t : Tendsto (fun n => chi p a n (refIndex j)) atTop (𝓝 (v * L^3)) := by
    refine (hv.mul_const (L^3)).congr' (Eventually.of_forall fun n => ?_)
    exact div_mul_cancel₀ _ (pow_pos hL _).ne'
  refine ⟨_, t, ?_⟩
  have ht := hcmp.add t
  simp only [sub_add_cancel, zero_add] at ht
  exact ge_of_tendsto ht hj

end Threshold

theorem hotMasses_only_coupling (p q : Parameters) (h : p.coupling = q.coupling) :
    hotMasses p = hotMasses q := by
  cases p; cases q
  simp only at h
  subst_vars
  rfl

theorem criticalMass_only_coupling (p q : Parameters) (h : p.coupling = q.coupling) :
    criticalMass p = criticalMass q := by
  rw [criticalMass, criticalMass, hotMasses_only_coupling p q h]

end QuarticField
end
