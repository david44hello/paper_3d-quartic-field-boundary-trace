-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CylinderGap
public import QuarticField.EndpointInput

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Mesh PinOrder

variable {p : Parameters} {K : Specification}

/-- Coalescence of the two extremal cut laws against increasing
cylinders in the order radius outside, mesh inside. -/
def Coalesces (p : Parameters) : Prop :=
  ∀ F, IncreasingCylinder F → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      expectation (boxes p n (4*R) true) F - expectation (boxes p n (4*R) false) F ≤ ε

theorem upper_cut (spin : Inputs.SpinInequalities) (h : InteriorApprox p K)
    {P : State} (hp : DLR p K P) {F : Field → ℝ} (hf : IncreasingCylinder F)
    (b : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, value b P F ≤ value b (boxes p n (4*R) b) F + ε := by
  have ht : Tendsto (fun R : ℕ => 4*R) atTop atTop :=
    tendsto_atTop_mono (fun R => by omega : ∀ R : ℕ, R ≤ 4*R) tendsto_id
  filter_upwards [ht.eventually (h.upper hp hf b (half_pos he))] with R hR
  filter_upwards [hR, fixed_cut p spin hf (4*R) b (half_pos he)] with n hn hc
  linarith only [hn,(abs_lt.mp hc).2]

/-- The two state approximations need not use related subsequences of
their original volumes. One fixed cube admits both mesh tails. -/
theorem compare_states (spin : Inputs.SpinInequalities) (h : InteriorApprox p K)
    (hc : Coalesces p) {P Q : State} (hp : DLR p K P) (hq : DLR p K Q) : Below P Q := by
  refine Below.iff_expectation.mpr fun F hf => le_of_forall_pos_le_add fun ε he => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨R,hu,hl,hh⟩ := ((upper_cut spin h hp hf true hd).and
    ((upper_cut spin h hq hf false hd).and (hc F hf _ hd))).exists
  obtain ⟨n,ha,hb,hg⟩ := (hu.and (hl.and hh)).exists
  simp only [value, Bool.false_eq_true, ↓reduceIte] at ha hb
  linarith only [ha,hb,hg]

theorem uniqueness (spin : Inputs.SpinInequalities) (h : InteriorApprox p K)
    (hc : Coalesces p) (hex : ∃ P, DLR p K P) : ∃! P, DLR p K P := by
  obtain ⟨P,hp⟩ := hex
  exact ⟨P,hp,fun Q hq => Orthants.antisymm hq.1.1 hp.1.1
    (compare_states spin h hc hq hp) (compare_states spin h hc hp hq)⟩

end BoundaryCost

end QuarticField
end
