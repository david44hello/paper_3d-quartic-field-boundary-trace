-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace QuarticField.SideBalls

/-- A nonzero linear functional is positive in some direction of norm at most one. -/
theorem exists_direction (L : Space →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ v : Space, ‖v‖ ≤ 1 ∧ 0 < L v := by
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (ContinuousLinearMap.ext hcon)
  have key : ∀ u : Space, 0 < L u → ∃ v : Space, ‖v‖ ≤ 1 ∧ 0 < L v := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    · rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hnorm) hu
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · exact key (-w) (by rw [map_neg]; linarith)
  · exact key w hpos

/-- A point near which a continuous defining function is positive avoids the closure. -/
theorem not_mem_closure_of_pos {D W : Set Space} {g : Space → ℝ} {p : Space}
    (hW : W ∈ 𝓝 p) (hg : ContinuousAt g p) (hp : 0 < g p)
    (hside : ∀ y ∈ W, y ∈ D ↔ g y < 0) : p ∉ closure D := by
  intro hcl
  have hev : ∀ᶠ y in 𝓝 p, y ∈ W ∧ 0 < g y :=
    (show ∀ᶠ y in 𝓝 p, y ∈ W from hW).and (hg.eventually (lt_mem_nhds hp))
  obtain ⟨y, ⟨hyW, hyg⟩, hyD⟩ := mem_closure_iff_nhds.mp hcl _ hev
  exact absurd ((hside y hyW).mp hyD) (not_lt.mpr hyg.le)

/-- Interior balls on either side, uniformly near one boundary point. -/
theorem local_side_balls {D U : Set Space} (hD : Regular D)
    (hU : U = D ∨ U = exterior D) {x : Space} (hx : x ∈ frontier D) :
    ∃ V ∈ 𝓝 x, ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ z ∈ V, z ∈ frontier D →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ y : Space, dist z y ≤ r ∧ Metric.closedBall y (c * r) ⊆ U := by
  obtain ⟨hopen, hloc⟩ := hD
  obtain ⟨g, W, hW, hsmooth, -, hderiv, hside⟩ := hloc x hx
  obtain ⟨v, hv, ha⟩ := exists_direction _ hderiv
  set L := fderiv ℝ g x with hLdef
  set a := L v with hadef
  have hstrict : HasStrictFDerivAt g L x :=
    (hsmooth.contDiffAt hW).hasStrictFDerivAt
      ((hsmooth.contDiffAt hW).differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have hbound : ∀ᶠ q : Space × Space in 𝓝 (x, x),
      ‖g q.1 - g q.2 - L (q.1 - q.2)‖ ≤ a / 4 * ‖q.1 - q.2‖ :=
    hstrict.isLittleO.def (by positivity)
  rw [nhds_prod_eq] at hbound
  obtain ⟨S, hS, hSb⟩ := (eventually_prod_self_iff'
    (r := fun q : Space × Space =>
      ‖g q.1 - g q.2 - L (q.1 - q.2)‖ ≤ a / 4 * ‖q.1 - q.2‖)).mp hbound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hW)
  have hcont : ∀ p ∈ Metric.ball x δ, ContinuousAt g p := by
    intro p hp
    have hWp : W ∈ 𝓝 p :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hp) (fun y hy => (hball hy).2)
    exact (hsmooth.contDiffAt hWp).continuousAt
  have hsideball : ∀ y ∈ Metric.ball x δ, y ∈ D ↔ g y < 0 :=
    fun y hy => hside y (hball hy).2
  set c := min 1 (a / (4 * (‖L‖ + 1))) with hcdef
  have hLpos : 0 < ‖L‖ + 1 := by positivity
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hcL : ‖L‖ * c ≤ a / 4 := by
    calc ‖L‖ * c ≤ (‖L‖ + 1) * (a / (4 * (‖L‖ + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hc.le hLpos.le
      _ = a / 4 := by field_simp
  -- The value of `g` in the small ball is controlled by the chosen direction.
  have hvalue : ∀ z ∈ Metric.ball x (δ / 2), z ∈ frontier D → ∀ r : ℝ, 0 < r → r ≤ δ / 8 →
      ∀ s : ℝ, |s| = 1 → ∀ p ∈ Metric.closedBall (z + (s * r) • v) (c * r),
        p ∈ Metric.ball x δ ∧ |g p - s * r * a| ≤ 3 / 4 * (a * r) := by
    intro z hz hzD r hr hrδ s hs p hp
    have hzδ : z ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hz
    have hgz : g z = 0 := by
      have hznot : z ∉ D := by
        have := hzD.2
        rwa [hopen.interior_eq] at this
      refine le_antisymm (not_lt.mp fun hpos => ?_)
        (not_lt.mp fun hneg => hznot ((hsideball z hzδ).mpr hneg))
      exact not_mem_closure_of_pos (Metric.isOpen_ball.mem_nhds hzδ) (hcont z hzδ) hpos
        hsideball hzD.1
    set h := p - (z + (s * r) • v) with hhdef
    have hh : ‖h‖ ≤ c * r := by
      rw [← dist_eq_norm]
      exact hp
    have hpz : p - z = (s * r) • v + h := by
      rw [hhdef]
      abel
    have hsv : ‖(s * r) • v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hv
    have hcr : c * r ≤ r := mul_le_of_le_one_left hr.le (min_le_left _ _)
    have hdist : ‖p - z‖ ≤ 2 * r := by
      rw [hpz]
      linarith [norm_add_le ((s * r) • v) h]
    have hpδ : p ∈ Metric.ball x δ := by
      rw [Metric.mem_ball] at hz ⊢
      have := dist_triangle p z x
      rw [dist_eq_norm p z] at this
      linarith
    refine ⟨hpδ, ?_⟩
    have hmain := hSb p (hball hpδ).1 z (hball hzδ).1
    have hLp : L (p - z) = s * r * a + L h := by
      rw [hpz, map_add, map_smul, smul_eq_mul]
    simp only [hgz, sub_zero, hLp, Real.norm_eq_abs] at hmain
    have hLh : |L h| ≤ a / 4 * r := by
      calc |L h| ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
        _ ≤ ‖L‖ * (c * r) := mul_le_mul_of_nonneg_left hh (norm_nonneg L)
        _ = ‖L‖ * c * r := by ring
        _ ≤ a / 4 * r := mul_le_mul_of_nonneg_right hcL hr.le
    have herr : a / 4 * ‖p - z‖ ≤ a / 4 * (2 * r) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    rw [abs_le] at hmain hLh ⊢
    constructor <;> linarith [hmain.1, hmain.2, hLh.1, hLh.2]
  have hcentre : ∀ (z : Space) (r s : ℝ), 0 < r → |s| = 1 →
      dist z (z + (s * r) • v) ≤ r := by
    intro z r s hr hs
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hv
  refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (by positivity), c, δ / 8, hc,
    by positivity, ?_⟩
  intro z hz hzD r hr hrδ
  have har : 0 < a * r := mul_pos ha hr
  rcases hU with rfl | rfl
  · refine ⟨z + ((-1 : ℝ) * r) • v, hcentre z r (-1) hr (by simp), fun p hp => ?_⟩
    obtain ⟨hpδ, hval⟩ := hvalue z hz hzD r hr hrδ (-1) (by simp) p hp
    rw [hsideball p hpδ]
    linarith [(abs_le.mp hval).2]
  · refine ⟨z + ((1 : ℝ) * r) • v, hcentre z r 1 hr (by simp), fun p hp => ?_⟩
    obtain ⟨hpδ, hval⟩ := hvalue z hz hzD r hr hrδ 1 (by simp) p hp
    exact not_mem_closure_of_pos (Metric.isOpen_ball.mem_nhds hpδ) (hcont p hpδ)
      (by linarith [(abs_le.mp hval).1]) hsideball

/-- The interior ball condition on both sides of a regular boundary, uniformly on compact
subsets. Distances and balls are those of the maximum norm on `Space`. -/
theorem side_balls {D K U : Set Space} (hD : Regular D) (hK : IsCompact K)
    (hKD : K ⊆ frontier D) (hU : U = D ∨ U = exterior D) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ y : Space, dist x y ≤ r ∧ Metric.closedBall y (c * r) ⊆ U := by
  refine hK.induction_on (p := fun S : Set Space =>
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ y : Space, dist x y ≤ r ∧ Metric.closedBall y (c * r) ⊆ U) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · rintro S T hST ⟨c, r₀, hc, hr₀, hT⟩
    exact ⟨c, r₀, hc, hr₀, fun x hx => hT x (hST hx)⟩
  · rintro S T ⟨c, r₀, hc, hr₀, hS⟩ ⟨d, t₀, hd, ht₀, hT⟩
    refine ⟨min c d, min r₀ t₀, lt_min hc hd, lt_min hr₀ ht₀, ?_⟩
    rintro x (hx | hx) r hr hrle
    · obtain ⟨y, hy, hsub⟩ := hS x hx r hr (hrle.trans (min_le_left _ _))
      exact ⟨y, hy, (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans hsub⟩
    · obtain ⟨y, hy, hsub⟩ := hT x hx r hr (hrle.trans (min_le_right _ _))
      exact ⟨y, hy, (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)).trans hsub⟩
  · intro x hx
    obtain ⟨V, hV, c, r₀, hc, hr₀, hlocal⟩ := local_side_balls hD hU (hKD hx)
    exact ⟨K ∩ V, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV), c, r₀, hc, hr₀,
      fun z hz => hlocal z hz.2 (hKD hz.1)⟩

end QuarticField.SideBalls
end
