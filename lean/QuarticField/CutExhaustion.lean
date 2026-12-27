-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutComparison
public import QuarticField.Exhaustion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoxSampling
variable {p : Parameters} {cut : Bool} {n : ℕ → ℕ} {D : ℕ → Finset Site}
  {P Q : ℕ → State} {T : State}

/-- Choose radii tending to infinity along the given mesh, however slowly
the outer cubes exhaust. The artificial initial radius one is used only
when no positive radius fits yet. -/
theorem radii (hn : Exhausts n D) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ j, 0 < r j) ∧
      ∀ᶠ j in atTop, (r j : ℝ) ≤ (mesh (n j))⁻¹ ∧ Shifted.Room (cube (n j) (r j)) (D j) 0 := by
  let good (j R : ℕ) := 0 < R ∧ (R : ℝ) ≤ (mesh (n j))⁻¹ ∧
    Shifted.Room (cube (n j) R) (D j) 0
  let S (j : ℕ) := (Finset.range (j + 1)).filter (good j)
  have eventually_mem (R : ℕ) (hR : 0 < R) : ∀ᶠ j in atTop, R ∈ S j := by
    filter_upwards [eventually_ge_atTop R, hn.1.eventually (fixed_radius_small R),
      hn.2.2 ((R : ℝ) + 1)] with j hj hmesh hsites
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      hR, hmesh, room_of_large hsites⟩
  let r (j : ℕ) := if h : (S j).Nonempty then (S j).max' h else 1
  have hr (j : ℕ) (h : (S j).Nonempty) : good j (r j) := by
    rw [show r j = (S j).max' h by simp [r,h]]
    exact (Finset.mem_filter.mp ((S j).max'_mem h)).2
  refine ⟨r, tendsto_atTop.2 ?_, ?_, ?_⟩
  · intro R
    filter_upwards [eventually_mem (R + 1) (Nat.succ_pos R)] with j hj
    have h : (S j).Nonempty := ⟨_, hj⟩
    rw [show r j = (S j).max' h by simp [r,h]]
    exact (Nat.le_succ _).trans (Finset.le_max' _ _ hj)
  · intro j
    by_cases h : (S j).Nonempty
    · exact (hr j h).1
    · simp [r,h]
  · filter_upwards [eventually_mem 1 Nat.one_pos] with j hj
    exact (hr j ⟨_, hj⟩).2

/-- Uniform closeness of all bounded local observables on each fixed
bounded region. This is stronger than pointwise convergence for cylinders. -/
def LocalClose (P Q : ℕ → State) : Prop :=
  ∀ U : Set Space, Bornology.IsBounded U → ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ F : Field → ℝ, Measurable[regionSigma U] F →
      (∀ X, |F X| ≤ M) → |expectation (P j) F - expectation (Q j) F| < ε

theorem LocalClose.symm (h : LocalClose P Q) : LocalClose Q P := by
  intro U hU M hM ε he
  filter_upwards [h U hU M hM ε he] with j hj F hf hb
  rw [abs_sub_comm]
  exact hj F hf hb

theorem LocalClose.subseq (h : LocalClose P Q) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) :
    LocalClose (P ∘ σ) (Q ∘ σ) :=
  fun U hU M hM ε he => hs.eventually (h U hU M hM ε he)

/-- The law of the replacement pins is shared by every local test. The
mesh sequence is unchanged and the new cube is centred at zero. -/
theorem match_boxes (spin : Inputs.SpinInequalities) (hn : Exhausts n D)
    (hp : ∀ j, Mixed cut p (n j) (D j) (P j)) (b : Bool) :
    ∃ (r : ℕ → ℕ) (Q : ℕ → State), Tendsto r atTop atTop ∧ (∀ j, 0 < r j) ∧
      (∀ᶠ j in atTop, (r j : ℝ) ≤ (mesh (n j))⁻¹ ∧ Shifted.Room (cube (n j) (r j)) (D j) 0) ∧
      (∀ j, Mixed b p (n j) (cube (n j) (r j)) (Q j)) ∧ LocalClose P Q := by
  obtain ⟨r, hr, hpos, hfit⟩ := radii hn
  have step (j : ℕ) : ∃ Q, Mixed b p (n j) (cube (n j) (r j)) Q ∧
      (Rare p (n j) → (r j : ℝ) ≤ (mesh (n j))⁻¹ →
        Shifted.Room (cube (n j) (r j)) (D j) 0 →
        ∀ U : Set Space, (∀ x, point (n j) x ∈ U → x ∈ cube (n j) (r j)) →
          ∀ F : Field → ℝ, Measurable[regionSigma U] F → ∀ M : ℝ, 0 ≤ M →
            (∀ X, |F X| ≤ M) → |expectation (P j) F - expectation Q F| ≤ 4 * M * mesh (n j)) := by
    by_cases h : Rare p (n j) ∧ (r j : ℝ) ≤ (mesh (n j))⁻¹ ∧
        Shifted.Room (cube (n j) (r j)) (D j) 0
    · obtain ⟨Q, hQ, hc⟩ := (hp j).inner h.1 (hpos j) h.2.1 h.2.2 b
      exact ⟨Q, hQ, fun _ _ _ => hc⟩
    · exact ⟨_, deterministic b p (n j) _ _ (fixed_admissible (n j) (r j) false),
        fun ha hb hc => (h ⟨ha, hb, hc⟩).elim⟩
  choose Q hQ close using step
  refine ⟨r, Q, hr, hpos, hfit, hQ, ?_⟩
  intro U hU M hM ε he
  obtain ⟨t, ht⟩ := hU.subset_closedBall 0
  have small : Tendsto (fun j => 4 * M * mesh (n j)) atTop (𝓝 0) := by
    simpa using (Cut.mesh_small.comp hn.1).const_mul (4 * M)
  filter_upwards [hfit, hn.1.eventually (rare p spin),
    (tendsto_natCast_atTop_atTop.comp hr).eventually (eventually_gt_atTop t),
    small.eventually (gt_mem_nhds he)] with j hj ha hR hε F hf hb
  refine (close j ha hj.1 hj.2 U ?_ F hf M hM hb).trans_lt hε
  intro x hx
  have h := ht hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact (mem_cube (hpos j) x).mpr (h.trans_lt hR)

theorem LocalClose.same_limit (h : LocalClose P Q) {L : State}
    (hp : LocalWeak P T) (hq : LocalWeak Q L) : T = L := by
  refine Orthants.determines T L hp.1 hq.1 ?_
  intro F hf
  obtain ⟨M, hM, hb⟩ := hf.bound
  obtain ⟨R, hr⟩ := (Mesh.cylinder_local hf).exists
  have lim : Tendsto (fun j => expectation (P j) F - expectation (Q j) F) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h _ Metric.isBounded_ball M hM ε he] with j hj
    rw [Real.dist_eq, sub_zero]
    exact hj F hr hb
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hp.cylinder hf).sub (hq.cylinder hf)) lim)

open scoped Patch in
theorem LocalClose.tight (h : LocalClose P Q) (hp : LocalWeak P T) : Patch.Tight Q := by
  intro d
  refine TightComparison.of_paired (P := Q) (U := Patch.region d) hp zero_le_one ?_
    (Patch.reader d) (Patch.reader_meas d) (Patch.reader_limit d)
  intro ε he
  filter_upwards [h (Patch.region d) Metric.isBounded_ball 1 zero_le_one ε he] with j hj F hf hb
  have e := abs_lt.mp (hj _ (observable hf) (fun _ => abs_unit hb _))
  change -ε < Recenter.E _ F (P j) - Recenter.E _ F (Q j) ∧
    Recenter.E _ F (P j) - Recenter.E _ F (Q j) < ε at e
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

/-- Local weak convergence tests more than local cylinders. Tightness of
the local dual coordinates and uniqueness on cylinders recover convergence
for every bounded continuous observable on the full space. -/
theorem LocalClose.transfer (h : LocalClose P Q) (hp : LocalWeak P T)
    (hq : ∀ j, FieldLaw (Q j)) : LocalWeak Q T := by
  refine ⟨hp.1, hq, fun F hf => tendsto_of_subseq_tendsto ?_⟩
  intro σ hσ
  have close := h.subseq hσ
  have lim := hp.subseq hσ
  obtain ⟨L, τ, hτ, hw⟩ := Patch.subseq (P := Q ∘ σ) (fun i => hq _)
    (close.tight lim)
  have eq := (close.subseq hτ.tendsto_atTop).same_limit (lim.subseq hτ.tendsto_atTop) hw
  subst L
  exact ⟨τ, hw.2.2 F hf⟩

/-- Match either kind of exhaustion by the other at the very same meshes,
with the same local limit for the entire sequence. -/
theorem match_limit (spin : Inputs.SpinInequalities) (hn : Exhausts n D)
    (hp : ∀ j, Mixed cut p (n j) (D j) (P j)) (hw : LocalWeak P T) (b : Bool) :
    ∃ (r : ℕ → ℕ) (Q : ℕ → State), Exhausts n (fun j => cube (n j) (r j)) ∧
      (∀ j, Mixed b p (n j) (cube (n j) (r j)) (Q j)) ∧ LocalWeak Q T := by
  obtain ⟨r, Q, hr, hpos, _, hQ, close⟩ := match_boxes spin hn hp b
  exact ⟨r, Q, Mesh.cube_exhausts hn.1 hr hpos, hQ,
    close.transfer hw (fun j => (hQ j).fieldLaw)⟩

end BoxSampling

variable {p : Parameters} {K : Specification} {T : State} {P : ℕ → State}
  {n : ℕ → ℕ} {D : ℕ → Finset Site}

/-- Section 8. Arbitrary growth rates and arbitrary admissible pin mixtures
give the same family of local limits with and without a cutoff. -/
theorem cutBoxLimit_iff_boxLimit (spin : Inputs.SpinInequalities) :
    CutBoxLimit p T ↔ BoxLimit p T := by
  constructor
  · rintro ⟨a, B, Q, ha, hQ, hw⟩
    obtain ⟨r, L, hr, hL, hl⟩ := BoxSampling.match_limit spin ha hQ hw false
    exact ⟨a, fun j => cube (a j) (r j), L, hr, hL, hl⟩
  · rintro ⟨a, B, Q, ha, hQ, hw⟩
    obtain ⟨r, L, hr, hL, hl⟩ := BoxSampling.match_limit (cut := false) spin ha hQ hw true
    exact ⟨a, fun j => cube (a j) (r j), L, hr, hL, hl⟩

theorem cutBoxLimit_iff_dlr (spin : Inputs.SpinInequalities)
    (fixed : Comparison.FixedDistance p) (common : CommonLaws p K) :
    CutBoxLimit p T ↔ DLR p K T := by
  rw [cutBoxLimit_iff_boxLimit spin]
  exact ⟨fun h => h.dlr (uniform_densities spin fixed) common,
    Mesh.converse spin fixed common (Patch.mixture_compact spin fixed common.references)⟩

namespace Patch
open TopologicalSpace

/-- Compact containment on every fixed region, from the fixed reference
comparison. Neither the pin distribution nor the outer radius is fixed. -/
theorem tight_cut (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) (hn : Exhausts n D)
    (hp : ∀ j, CutMixture p (n j) (D j) (P j)) : Tight P := by
  intro d
  obtain ⟨k, ⟨S, hS⟩, hk⟩ := (refs.and (Threshold.ref_tendsto.eventually
    (eventually_gt_atTop (2 * ((d : ℝ) + 1))))).exists
  obtain ⟨C, hC, hpair⟩ := Recenter.paired_cut spin fixed (TightComparison.encloses_region d hk)
  exact TightComparison.of_paired (P := P) (hS.2.subseq hn.1) hC (hpair n D P hn hp)
    (reader d) (reader_meas d) (reader_limit d)

theorem cut_mixtures (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (refs : References p) (hn : Exhausts n D)
    (hp : ∀ j, CutMixture p (n j) (D j) (P j)) :
    ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q :=
  subseq (fun j => (hp j).fieldLaw) (tight_cut spin fixed refs hn hp)

theorem cut_clusters (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (hn : Exhausts n D)
    (hp : ∀ j, CutMixture p (n j) (D j) (P j)) :
    ∃ Q : State, DLR p K Q ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q := by
  obtain ⟨Q, σ, hσ, hw⟩ := cut_mixtures spin fixed common.references hn hp
  have he : Exhausts (n ∘ σ) (D ∘ σ) :=
    ⟨hn.1.comp hσ.tendsto_atTop, fun i => hn.2.1 _, fun R => hσ.tendsto_atTop.eventually (hn.2.2 R)⟩
  have hl : CutBoxLimit p Q := ⟨n ∘ σ, D ∘ σ, P ∘ σ, he, fun i => hp _, hw⟩
  exact ⟨Q, (cutBoxLimit_iff_dlr spin fixed common).mp hl, σ, hσ, hw⟩

end Patch

end QuarticField
end
