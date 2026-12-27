-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Response

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
open Cut

namespace Inputs

theorem SpinInequalities.finite (h : SpinInequalities) : FiniteComparisons := by
  intro V _ J a l b ha hl sym nn
  have hs := h.covariance V J a l b ha hl sym nn
  refine ⟨?_, h.gks V J a l b ha hl sym nn, ?_⟩
  · intro f g hfg i
    exact monotone_mean J f (fun _ => 6*a + a^3*b) (fun _ => l*a^3)
      (fun _ => mul_pos hl (pow_pos ha _)) (fun q u v => (hs q u v).1) hfg i
  · intro f i
    simp only [sq]
    exact (hs f i i).2

/-- Lemma 2.1 with no separate assumption of monotonicity in the pins.
Use R = ℤ for finite cubes and R = ZMod (period n s) for tori. -/
theorem cost_of_cut (p : Parameters) (hg : GreenBounds) (hc : SpinInequalities) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ (R : Type) [Ring R] (F P : Finset (Fin 3 → R)), Disjoint F P →
      ∀ (g : ↥F → ℝ) (η : ↥P → ℝ), (∀ i, |g i| ≤ (mesh n ^ 2)⁻¹) →
      (∀ j, |η j| ≤ (mesh n)⁻¹) →
      Cost (conditionalVolume p n F P g η) (mesh n) c :=
  cost p hg hc.finite

end Inputs

end QuarticField
end
