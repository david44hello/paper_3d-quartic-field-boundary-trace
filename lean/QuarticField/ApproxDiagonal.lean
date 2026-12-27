-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderTests
public import QuarticField.CommonMesh

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology
namespace QuarticField.Mesh

/-- Subsequential local compactness for mixtures of admissible pins on
growing cubes, with no relation required between the two scales. -/
def MixtureCompact (p : Parameters) : Prop :=
  ∀ (n r : ℕ → ℕ) (P : ℕ → State), Tendsto n atTop atTop → Tendsto r atTop atTop →
    (∀ j, Mixture p (n j) (cube (n j) (r j)) (P j)) →
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q

/-- A single mixture approximates all the requested expectations.
The threshold for the mesh index may depend on the radius. -/
def FiniteMixtureApprox (p : Parameters) (P : State) : Prop :=
  ∀ (m : ℕ) (F : Fin m → Field → ℝ), (∀ i, IncreasingCylinder (F i)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∃ Q, Mixture p n (cube n R) Q ∧
        ∀ i, |expectation P (F i) - expectation Q (F i)| < ε

variable {p : Parameters} {P : State}

/-- At stage j first choose a radius above j, then a mesh index at
least j for that radius. Each fixed test is included from its index on. -/
theorem FiniteMixtureApprox.diagonal (ap : FiniteMixtureApprox p P)
    {F : ℕ → Field → ℝ} (hF : ∀ i, IncreasingCylinder (F i)) :
    ∃ (n r : ℕ → ℕ) (Q : ℕ → State), Tendsto n atTop atTop ∧ Tendsto r atTop atTop ∧
      (∀ j, 0 < r j) ∧ (∀ j, Mixture p (n j) (cube (n j) (r j)) (Q j)) ∧
      ∀ i, Tendsto (fun j => expectation (Q j) (F i)) atTop (𝓝 (expectation P (F i))) := by
  have step (j : ℕ) : ∃ (R n : ℕ) (Q : State), j < R ∧ j ≤ n ∧
      Mixture p n (cube n R) Q ∧
      ∀ i ≤ j, |expectation P (F i) - expectation Q (F i)| < tol j := by
    have h := ap (j + 1) (fun i => F i.val) (fun i => hF i.val) (tol j) (tol_pos j)
    obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop j).and h).exists
    obtain ⟨n, hn, Q, hm, he⟩ := ((eventually_ge_atTop j).and htail).exists
    exact ⟨R, n, Q, hR, hn, hm, fun i hi => he ⟨i, Nat.lt_succ_of_le hi⟩⟩
  choose r n Q hr hn hm he using step
  refine ⟨n, r, Q, tendsto_atTop_mono hn tendsto_id,
    tendsto_atTop_mono (fun j => (hr j).le) tendsto_id,
    fun j => (Nat.zero_le j).trans_lt (hr j), hm, ?_⟩
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop i, tol_zero.eventually (gt_mem_nhds hε)] with j hij hj
  rw [Real.dist_eq, abs_sub_comm]
  exact (he j i hij).trans hj

/-- Any subsequence of the chosen positive-radius cubes still exhausts
space, including the closed ball of each prescribed real radius. -/
theorem cube_exhausts {n r : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : Tendsto r atTop atTop) (hpos : ∀ j, 0 < r j) :
    Exhausts n (fun j => cube (n j) (r j)) := by
  refine ⟨hn, fun j => cube_region (hpos j), ?_⟩
  intro M
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hr).eventually
    (eventually_gt_atTop M)] with j hj
  exact fun x hx => (mem_cube (hpos j) x).mpr (hx.trans_lt hj)

/-- Final diagonal step of the converse in Proposition 5.1. The countable
family determines both orders on field laws, hence identifies the limit
of the extracted subsequence with the target law. -/
theorem MixtureCompact.box_limit (tight : MixtureCompact p) (hp : FieldLaw P)
    (ap : FiniteMixtureApprox p P) : BoxLimit p P := by
  obtain ⟨F, hF, tests⟩ := OrderTests.test_family
  obtain ⟨n, r, Q, hn, hr, hpos, hm, hlim⟩ := ap.diagonal hF
  obtain ⟨L, σ, hσ, hw⟩ := tight n r Q hn hr hm
  have heq (i : ℕ) : expectation P (F i) = expectation L (F i) :=
    tendsto_nhds_unique ((hlim i).comp hσ.tendsto_atTop) (hw.cylinder (hF i))
  have hPL : P = L := Orthants.antisymm hp hw.1
    (tests P L hp hw.1 fun i => (heq i).le)
    (tests L P hw.1 hp fun i => (heq i).ge)
  rw [hPL]
  exact ⟨n ∘ σ, fun j => cube (n (σ j)) (r (σ j)), Q ∘ σ,
    cube_exhausts (hn.comp hσ.tendsto_atTop) (hr.comp hσ.tendsto_atTop)
      (fun j => hpos (σ j)), fun j => hm (σ j), hw⟩

end QuarticField.Mesh
end
