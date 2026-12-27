-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GrowingApprox
public import QuarticField.GibbsCompact

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
variable {p : Parameters} {K : Specification} {n s : ℕ → ℕ} {P : State}

/-- Use a common shell resampling for the first j tests. The radius is
chosen before the mesh and may diverge arbitrarily slowly. -/
theorem growing_box (spin : Inputs.SpinInequalities) (tight : MixtureCompact p)
    (hn : Tendsto n atTop atTop) (hs : Tendsto s atTop atTop)
    (hp : LocalWeak (fun j => torusState p (n j) (s j)) P) : BoxLimit p P := by
  obtain ⟨F,hF,tests⟩ := OrderTests.test_family
  have step (j : ℕ) : ∃ (R b : ℕ) (Q : State), j < R ∧ j ≤ b ∧
      Mixture p b (cube b R) Q ∧
      ∀ i ≤ j, |expectation P (F i) - expectation Q (F i)| < tol j := by
    let G : Fin (j+1) → Field → ℝ := fun i => F i.val
    have hG (i : Fin (j+1)) : IncreasingCylinder (G i) := hF i.val
    obtain ⟨R,hR,hl⟩ := ((eventually_gt_atTop j).and
      (eventually_all.mpr (fun i => cylinder_local (hG i)))).exists
    have hhalf := half_pos (tol_pos j)
    have hstep := GrowingApprox.finite p spin (Nat.zero_le j |>.trans_lt hR)
      (j+1) G hG hl hhalf
    have close := eventually_all.mpr (fun i => Metric.tendsto_nhds.mp
      (hp.cylinder (hG i)) _ hhalf)
    obtain ⟨a,ha,hb,hc,hd⟩ := ((hn.eventually (eventually_ge_atTop j)).and
      ((hs.eventually (eventually_ge_atTop (8*R))).and
        ((hn.eventually hstep).and close))).exists
    obtain ⟨Q,hQ,he⟩ := hc (s a) (by unfold side; omega)
    refine ⟨R,n a,Q,hR,ha,hQ,fun i hi => ?_⟩
    let k : Fin (j+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have h1 := hd k
    rw [dist_comm,Real.dist_eq] at h1
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 (he k)).trans_eq (add_halves _))
  choose r b Q hr hb hQ he using step
  have hn' : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono (fun j => (hr j).le) tendsto_id
  obtain ⟨L,σ,hσ,hlim⟩ := tight b r Q hn' hr' hQ
  have eq (i : ℕ) : expectation P (F i) = expectation L (F i) := by
    have hx : Tendsto (fun j => expectation (Q j) (F i)) atTop (𝓝 (expectation P (F i))) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [eventually_ge_atTop i,tol_zero.eventually (gt_mem_nhds hε)] with j hij ht
      rw [Real.dist_eq,abs_sub_comm]
      exact (he j i hij).trans ht
    exact tendsto_nhds_unique (hx.comp hσ.tendsto_atTop) (hlim.cylinder (hF i))
  have hPL := Orthants.antisymm hp.1 hlim.1 (tests P L hp.1 hlim.1 fun i => (eq i).le)
    (tests L P hlim.1 hp.1 fun i => (eq i).ge)
  rw [hPL]
  exact ⟨b ∘ σ,fun j => cube (b (σ j)) (r (σ j)),Q ∘ σ,
    cube_exhausts (hn'.comp hσ.tendsto_atTop) (hr'.comp hσ.tendsto_atTop)
      (fun j => (Nat.zero_le _).trans_lt (hr (σ j))),fun j => hQ _,hlim⟩

theorem growing_dlr (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (hn : Tendsto n atTop atTop) (hs : Tendsto s atTop atTop)
    (hp : LocalWeak (fun j => torusState p (n j) (s j)) P) : DLR p K P :=
  (growing_box spin (Patch.mixture_compact spin fixed common.references) hn hs hp).dlr
    (uniform_densities spin fixed) common

end Mesh

end QuarticField
end
