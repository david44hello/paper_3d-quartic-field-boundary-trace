-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutResample

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField
namespace BoxSampling
open Recenter

variable {n R : ℕ} {D : Finset Site}

theorem room_of_large (big : ∀ x, ‖point n x‖ ≤ (R : ℝ) + 1 → x ∈ D) :
    Shifted.Room (cube n R) D 0 := by
  have hsub : cube n (R + 1) ⊆ D := by
    intro x hx
    have hu := (mem_cube (Nat.succ_pos R) x).mp hx
    exact big _ (by simpa using hu.le)
  constructor
  · intro x hx
    rw [add_zero]
    exact hsub (Shifted.cube_mono (Nat.le_succ R) hx)
  · intro j hj
    rw [add_zero]
    refine hsub (Shifted.cube_iff.mpr fun i => ?_)
    have h := Shifted.face hj i
    have hp : 0 < (2 : ℤ) ^ (n + 1) := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

theorem fixed_radius_small (R : ℕ) : ∀ᶠ n in atTop, (R : ℝ) ≤ (mesh n)⁻¹ := by
  have h : Tendsto (fun n => (R : ℝ) * mesh n) atTop (𝓝 0) := by
    simpa using Cut.mesh_small.const_mul (R : ℝ)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← one_div, le_div_iff₀ (mesh_pos n)]
  exact hn.le

theorem observable {U : Set Space} {F : Inside U → ℝ} (hf : Measurable F) :
    Measurable[regionSigma U] (fun X => F (observe U X)) :=
  hf.comp (show Measurable[regionSigma U] (observe U) from Measurable.of_comap_le le_rfl)

theorem abs_unit {X : Type*} {F : X → ℝ} (hb : ∀ x, F x ∈ Icc 0 1) (x : X) :
    |F x| ≤ 1 := (abs_of_nonneg (hb x).1).trans_le (hb x).2

private theorem transfer {C ε a x y z : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hs : (C + 1) * a ≤ ε / 2) (hxy : |x - y| ≤ a) (hyz : Within C (ε / 2) y z) :
    Within C ε x z := by
  obtain ⟨hl, hu⟩ := abs_le.mp hxy
  constructor
  · linarith only [hu, hyz.1, hs, mul_nonneg hc ha]
  · linarith only [hyz.2, hs, ha, mul_le_mul_of_nonneg_left hl hc]

end BoxSampling

namespace Recenter
open BoxSampling
variable {p : Parameters} {W : Set Space} {s : ℕ}

/-- One fixed buffered cube and one constant work uniformly over larger
lattice volumes, mixtures of admissible pins and all unit-valued tests.
The reference torus is in the same mesh, with fixed index s. -/
theorem uniform_boxes (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ (D : Finset Site), (∀ x, ‖point n x‖ ≤ (R : ℝ) + 1 → x ∈ D) →
      ∀ (cut : Bool) (P : State), BoxSampling.Mixed cut p n D P →
      ∀ F : Inside W → ℝ, Measurable F → (∀ y, F y ∈ Icc 0 1) →
        Within C ε (E W F P) (E W F (torusState p n s)) := by
  obtain ⟨z, r, K, hk, hsub, hchart⟩ := chart hs
  obtain ⟨C, hC, hc⟩ := Buffered.local_comparison p spin fixed hk Metric.isOpen_ball
    Metric.isBounded_ball hsub
  have hW : Bornology.IsBounded W := by
    obtain ⟨w, hw⟩ := hs
    exact Metric.isBounded_ball.subset (subset_closure.trans hw)
  obtain ⟨t, ht⟩ := hW.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_gt (max (max 0 t) (r + ‖z‖ + 2))
  have hpos : 0 < R := by
    exact_mod_cast (le_max_left 0 t).trans_lt ((le_max_left _ _).trans_lt hR)
  have htR : t < (R : ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hzR : r + ‖z‖ + 2 < (R : ℝ) := (le_max_right _ _).trans_lt hR
  refine ⟨C, hC, R, hpos, ?_⟩
  intro ε he
  have hsmall : Tendsto (fun n => (C + 1) * (4 * 1 * mesh n)) atTop (𝓝 0) := by
    simpa using (Cut.mesh_small.const_mul (4 * 1 : ℝ)).const_mul (C + 1)
  filter_upwards [hc _ (half_pos he), hchart, Cut.small_field p.field,
    Cut.mesh_small.eventually (gt_mem_nhds zero_lt_one), rare p spin, fixed_radius_small R,
    hsmall.eventually (gt_mem_nhds (half_pos he))] with n hn hg hfield hm hrare hmesh hcost
  intro D hD cut P hp
  obtain ⟨Q, hQ, close⟩ := hp.inner hrare hpos hmesh (room_of_large hD) false
  have sitesW (x : Site) (hx : point n x ∈ W) : x ∈ cube n R := by
    have hu := ht hx
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact (mem_cube hpos x).mpr (hu.trans_lt htR)
  obtain ⟨B, hB⟩ := sites n (Metric.isBounded_ball (x := (0 : Space)) (r := r))
  have fit := fits hg.1 hB
  have hr := room hB (D := cube n R)
    (fun x hx => (mem_cube hpos x).mpr (hx.trans_lt hzR)) hm.le
  have hb (x) (hx : point n x ∈ W) : x - offset n z ∈ B :=
    (hB _).mpr (hsub (subset_closure (hg.2 x hx)))
  intro F hf hbound
  have hcomp := compare fit hr hb hg.2 hfield (hn B hB) (mixed_uncut.mp hQ) hf hbound
  have ha := mesh_pos n
  exact BoxSampling.transfer hC (by positivity) hcost.le
    (close W sitesW _ (observable hf) 1 zero_le_one (fun _ => abs_unit hbound _)) hcomp

/-- Both inequalities of local comparison for every exhausting sequence
of cut boxes. The constant is independent of the exhaustion. -/
theorem paired_cut (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ) (D : ℕ → Finset Site) (P : ℕ → State),
      Exhausts a D → (∀ j, CutMixture p (a j) (D j) (P j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ F : Inside W → ℝ,
        Measurable F → (∀ y, F y ∈ Icc 0 1) →
        Within C ε (E W F (P j)) (E W F (torusState p (a j) s)) := by
  obtain ⟨C, hC, R, _, h⟩ := uniform_boxes spin fixed hs
  refine ⟨C, hC, fun a D P ha hp ε he => ?_⟩
  filter_upwards [ha.1.eventually (h ε he), ha.2.2 ((R : ℝ) + 1)] with j hj hd
  exact hj (D j) hd true (P j) (hp j)

end Recenter
end QuarticField
end
