-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LinearPins
public import QuarticField.HullMixture
public import QuarticField.ApproxDiagonal
public import QuarticField.EventualHull

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open ExteriorTests

variable {p : Parameters} {K : Specification} {P : State}

theorem AllIntervals.approx (h : AllIntervals p P) : FiniteMixtureApprox p P := by
  intro m F hF ε he
  choose C hC using fun i => bounded (hF i)
  let M := ∑ i, |C i|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (R n : ℕ) (x) (hx : x ∈ vectors p n R F) : ‖x‖ ≤ M := by
    obtain ⟨η,_,rfl⟩ := hx
    rw [pi_norm_le_iff_of_nonneg hm]
    intro i
    rw [Real.norm_eq_abs]
    have hu := hC i true (pinnedField p n (cube n R) η)
    simp only [value,↓reduceIte] at hu
    exact hu.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  filter_upwards [directions h hF] with R hR
  filter_upwards [eventual_hull (fun n => vectors p n R F) (fun i => expectation P (F i))
    (bound R) hR ε he] with n hn
  obtain ⟨y,hy,hd⟩ := hn
  obtain ⟨Q,hQ,hq⟩ := HullMixture.realize p n R m F hF hy
  refine ⟨Q,hQ,fun i => ?_⟩
  rw [hq,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans_lt hd

theorem MixtureCompact.box (tight : MixtureCompact p) : CompactBoxes p := by
  intro n r hn hr b
  obtain ⟨Q,σ,hσ,hQ⟩ := tight n r (fun j => fixedBox p (n j) (r j) b) hn hr
    (fun j => deterministic_mixture p (n j) _ _ (fixed_admissible _ _ _))
  exact ⟨Q,σ,hσ,hQ⟩

/-- Simultaneous approximation followed by a single diagonal extraction
for a countable order-determining family. -/
theorem converse (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : MixtureCompact p) (hp : DLR p K P) : BoxLimit p P := by
  have hi : AllIntervals p P := by
    intro R hR D hD g hg M hM F hf hl he
    exact state_envelope spin common (uniform_densities spin fixed) tight.box.exists_limit
      hp hR D hD hg hM hf hl he
  exact tight.box_limit hp.1.1 hi.approx

/-- A weak limit of growing continuum reference tori satisfies the same
pin intervals. Here the exterior test can simply be the constant one. -/
theorem reference_intervals (spin : Inputs.SpinInequalities) {sides : ℕ → ℕ} {T : ℕ → State}
    (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) (ht : LocalWeak T P) :
    AllIntervals p P := by
  intro R hR D hD g hg M hM F hf hl he c δ hd hpin
  apply le_of_tendsto ((ht.2.2 F hf).sub_const c).abs
  filter_upwards [href,hs.eventually (eventually_ge_atTop ((8*R:ℕ):ℝ))] with j hj hj'
  have hr : 8*R ≤ side (sides j) := by exact_mod_cast hj'
  have h1 : Test01 (chart (sides j) ∩ exterior D.val) (fun _ => 1) := by
    simpa using (Test01.compl (Test01.zero (W := chart (sides j) ∩ exterior D.val)))
  have hu := PinInterval.transfer spin hR hr hD hj hf hl hd hpin _ h1
  simpa [expectation] using hu

theorem reference_dlr (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : MixtureCompact p) {sides : ℕ → ℕ} {T : ℕ → State}
    (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) (ht : LocalWeak T P) :
    DLR p K P :=
  (tight.box_limit ht.1 (AllIntervals.approx (reference_intervals spin hs href ht))).dlr
    (uniform_densities spin fixed) common

end Mesh

end QuarticField
end
