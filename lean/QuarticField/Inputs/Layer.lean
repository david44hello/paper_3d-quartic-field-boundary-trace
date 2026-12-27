-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CoverComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Layer
open LatticeGibbs.Quartic Buffered

variable {I : Type} [Fintype I]

/-- Difference of two boundary sources. Only the changed pins adjacent
to the free graph matter. The midpoint can be absorbed into an arbitrary
background field, leaving pin values ± half the difference. -/
def Change (n : ℕ) (e : I → Site) (region : Site → Prop) (d : I → ℝ) : Prop :=
  ∃ (T : Type) (inst : Fintype T) (loc : T → Site) (b : T → ℝ),
    letI := inst
    Function.Injective loc ∧ (∀ j, |b j| ≤ 2 / mesh n) ∧
    (∀ i j, adj (e i) (loc j) → b j ≠ 0 → region (loc j)) ∧
    ∀ i, d i = ∑ j, interaction n adj (e i) (loc j) * b j

/-- J, Lemma 5.2(i),(ii) at zero added mass, written for the four source
vectors after cancelling factors supported just on the pins. The free
sites may omit any further pinned sites in the annulus. -/
def Extremum (p : Parameters) : Prop :=
  ∀ k n : ℕ, 8*mesh k ≤ 1/4 → k ≤ n →
    ∀ (I : Type) [Fintype I] (e : I → Site) (J : I → I → ℝ),
    Function.Injective e → (∀ i, e i ∈ free n (mesh k)) →
    (∀ i j, J i j = interaction n adj (e i) (e j)) →
    ∀ u v w z : I → ℝ, u - w = z - v →
    Change n e (fun x => ‖point n x‖ ≤ mesh k) (u - w) →
    Change n e (fun x => ‖point n x‖ = 8*mesh k) (u - z) →
    let F := integralZ p n J
    |Real.log (F u * F v / (F w * F z))| ≤ gamma p n (mesh k) 0

end Layer

end QuarticField
end
