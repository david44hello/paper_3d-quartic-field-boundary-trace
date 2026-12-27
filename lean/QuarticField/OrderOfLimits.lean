-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.EndpointMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open PinOrder

theorem iterated {a : ℕ → ℕ → ℝ} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, |a R n - x| ≤ ε) :
    Tendsto (fun R => liminf (a R) atTop) atTop (𝓝 x) ∧
      Tendsto (fun R => limsup (a R) atTop) atTop (𝓝 x) := by
  have limits (ε : ℝ) (he : 0 < ε) : ∀ᶠ R in atTop,
      dist (liminf (a R) atTop) x < ε ∧ dist (limsup (a R) atTop) x < ε := by
    filter_upwards [h _ (half_pos he)] with R hR
    have lo : ∀ᶠ n in atTop, x-ε/2 ≤ a R n :=
      hR.mono fun n h => by linarith only [(abs_le.mp h).1]
    have hi : ∀ᶠ n in atTop, a R n ≤ x+ε/2 :=
      hR.mono fun n h => by linarith only [(abs_le.mp h).2]
    have hb := isBoundedUnder_of_eventually_le hi
    have ha := isBoundedUnder_of_eventually_ge lo
    have hl := le_liminf_of_le hb.isCoboundedUnder_ge lo
    have hu := limsup_le_of_le ha.isCoboundedUnder_le hi
    have hm := liminf_le_limsup hb ha
    rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun ε he => (limits ε he).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun ε he => (limits ε he).mono fun _ h => h.2⟩

variable {p : Parameters} {K : Specification} {b : Bool} {Q : State}

/-- Any persistent excess produces a sequence with mesh tending to zero
and radius tending to infinity. Its cluster point violates extremality. -/
theorem Clusters.outer (h : Clusters p K) (hq : EndLaw p K b Q)
    {F : Field → ℝ} (hf : IncreasingCylinder F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      value b (fixedBox p n R b) F < value b Q F + ε := by
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hex (i : ℕ) : ∃ n ≥ i, ¬ value b (fixedBox p n (r i) b) F < value b Q F + ε := by
    obtain ⟨n,hn',hi⟩ := ((not_eventually.mp (hr' i)).and_eventually (eventually_ge_atTop i)).exists
    exact ⟨n,hi,hn'⟩
  choose n hn hb using hex
  have hnt : Tendsto n atTop atTop :=
    tendsto_atTop_mono hn tendsto_id
  obtain ⟨P,hp,σ,hσ,hw⟩ := h n r hnt hr.tendsto_atTop b
  have he' := (hq.comp hp hf).trans_lt (lt_add_of_pos_right (value b Q F) he)
  obtain ⟨j,hj⟩ := ((value_limit hw b hf).eventually (gt_mem_nhds he')).exists
  exact hb _ hj

theorem cut_iterated (spin : Inputs.SpinInequalities) (h : Clusters p K)
    (approx : InteriorApprox p K) (hq : EndLaw p K b Q)
    {F : Field → ℝ} (hf : IncreasingCylinder F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, |expectation (boxes p n R b) F - expectation Q F| ≤ ε := by
  filter_upwards [h.outer hq hf (half_pos he), approx.upper hq.1 hf b (half_pos he)] with R hu hl
  filter_upwards [hu,hl,fixed_cut p spin hf R b (half_pos he)] with n hu' hl' hc
  have ht : |value b (boxes p n R b) F - value b Q F| ≤ ε := by
    obtain ⟨hc1,hc2⟩ := abs_lt.mp hc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  cases b
  · simpa only [value, Bool.false_eq_true, ↓reduceIte, neg_sub_neg, abs_sub_comm] using ht
  · exact ht

/-- Proposition 8.1, the common mesh and both signed limits, taking mesh
refinement before radius growth, given tightness and the fixed-cube
approximation of Section 5. -/
theorem extremal (spin : Inputs.SpinInequalities) (approx : InteriorApprox p K)
    (tight : Clusters p K) :
    ∃ lo hi, Endpoints p K lo hi ∧ Extreme p K lo ∧ Extreme p K hi ∧ ExtremalApprox p lo hi := by
  obtain ⟨n,hn,h⟩ := selected spin approx tight
  obtain ⟨lo,hl,hl₁,hl₂⟩ := h false
  obtain ⟨hi,hh,hh₁,hh₂⟩ := h true
  have endp : Endpoints p K lo hi :=
    ⟨hl.1, hh.1, fun P hp => ⟨hl.2 P hp, hh.2 P hp⟩⟩
  obtain ⟨el,eh⟩ := Orthants.extreme endp
  refine ⟨lo,hi,endp,el,eh,boxes p,is_box p,⟨n,hn,hl₂,hh₂,hl₁,hh₁⟩,?_⟩
  intro F hf
  exact ⟨(iterated (a := fun R n => expectation (boxes p n R false) F)
    (fun _ he => cut_iterated spin tight approx hl hf he)).1,
    (iterated (a := fun R n => expectation (boxes p n R true) F)
    (fun _ he => cut_iterated spin tight approx hh hf he)).2⟩

end Mesh

end QuarticField
end
