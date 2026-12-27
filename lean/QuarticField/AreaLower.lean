-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace QuarticField.AreaLower
open QuarticField.SurfaceGrowth

/-- Project from the Euclidean space in the definition of area to a coordinate
plane with the maximum norm. Both steps of this projection are contractions. -/
theorem projection_area_le (i : Fin 3) (S : Set Space) :
    volume (drop i '' S) ≤ area S := by
  let f : EuclideanSpace ℝ (Fin 3) → Space := fun v j => v j
  have hlip : LipschitzWith 1 (fun v => drop i (f v)) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j => PiLp.dist_apply_le v w (i.succAbove j)
  have hsub : drop i '' S ⊆ (fun v => drop i (f v)) '' (f ⁻¹' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨WithLp.toLp 2 y, hy, rfl⟩
  rw [← plane_area]
  refine (measure_mono hsub).trans ?_
  simpa only [area, f, ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    hlip.hausdorffMeasure_image_le zero_le_two (f ⁻¹' S)

/-- Finiteness for passing to real area. Compactness is needed only on the frontier. -/
theorem area_ball_lt_top {D : Set Space} (hD : Regular D) (hK : IsCompact (frontier D))
    (x : Space) {r : ℝ} (hr : 0 < r) : area (frontier D ∩ Metric.ball x r) < ∞ := by
  refine hK.induction_on (p := fun s => area (s ∩ Metric.ball x r) < ∞) ?_ ?_ ?_ ?_
  · simp [area]
  · intro s t hst ht
    exact (area_mono (inter_subset_inter hst (Subset.refl _))).trans_lt ht
  · intro s t hs ht
    rw [union_inter_distrib_right]
    exact (area_union _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, ht⟩)
  · intro z hz
    obtain ⟨N, hN, i, K, hK', hh⟩ := local_chart hD hz
    obtain ⟨A, -, hA⟩ := chart_area hK' hh
    exact ⟨N ∩ frontier D, inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin,
      (hA x r hr).trans_lt ENNReal.ofReal_lt_top⟩

/-- A disk in the projection gives a lower bound with the normalization of
`surfaceMeasure`. The disk is a square in the plane's maximum norm. -/
theorem lower_of_projection {D : Set Space} (hD : Regular D) (hK : IsCompact (frontier D))
    {i : Fin 3} {x : Space} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : Metric.ball (drop i x) t ⊆ drop i '' (frontier D ∩ Metric.ball x r)) :
    Real.pi / 4 * (2 * t) ^ 2 ≤ (surfaceMeasure (frontier D)).real (Metric.ball x r) := by
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 3) => (fun j => v j : Space)) := by
    fun_prop
  have hS : MeasurableSet (Metric.ball x r ∩ frontier D) :=
    measurableSet_ball.inter isClosed_frontier.measurableSet
  rw [measureReal_def, surfaceMeasure, Measure.restrict_apply measurableSet_ball, smul_apply,
    Measure.map_apply hm hS, smul_eq_mul, inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (ENNReal.ofReal_le_iff_le_toReal (area_ball_lt_top hD hK x hr).ne).mp
  have hb := (measure_mono (μ := volume) h).trans (projection_area_le i _)
  rwa [Real.volume_pi_ball _ ht, Fintype.card_fin] at hb

/-- Two points on one fiber, on opposite sides of an open set, force a
frontier point on that fiber inside the same ball. -/
theorem fiber_crossing {D : Set Space} (ho : IsOpen D) {x : Space} {r : ℝ}
    {i : Fin 3} {u : Fin 2 → ℝ} {p q : Space}
    (hp : p ∈ Metric.ball x r) (hpu : drop i p = u) (hpD : p ∈ D)
    (hq : q ∈ Metric.ball x r) (hqu : drop i q = u) (hqD : q ∉ D) :
    u ∈ drop i '' (frontier D ∩ Metric.ball x r) := by
  let F := {y : Space | drop i y = u}
  have hF : Convex ℝ F := by
    intro y hy z hz a b _ _ hab
    change drop i y = u at hy
    change drop i z = u at hz
    change drop i (a • y + b • z) = u
    ext j
    change a * drop i y j + b * drop i z j = u j
    rw [hy, hz, ← add_mul, hab, one_mul]
  have hc := ((convex_ball x r).inter hF).isPreconnected
  by_contra hnone
  have hsub : Metric.ball x r ∩ F ⊆ D ∪ (closure D)ᶜ := by
    rintro y ⟨hy, hyu⟩
    by_cases hyD : y ∈ D
    · exact Or.inl hyD
    · refine Or.inr fun hcl => hnone ⟨y, ⟨?_, hy⟩, hyu⟩
      rw [ho.frontier_eq]
      exact ⟨hcl, hyD⟩
  have hdis : Disjoint D (closure D)ᶜ :=
    disjoint_left.mpr fun _ h hn => hn (subset_closure h)
  exact hqD (hc.subset_left_of_subset_union ho isClosed_closure.isOpen_compl hdis hsub
    ⟨p, ⟨hp, hpu⟩, hpD⟩ ⟨hq, hqu⟩)

/-- Choose the sign of a coordinate vector so the linearized defining
function increases along it. -/
private theorem oriented_axis {L : Space →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ (i : Fin 3) (v : Space), drop i v = 0 ∧ ‖v‖ = 1 ∧ 0 < L v := by
  obtain ⟨i, hi⟩ := exists_axis hL
  let e : Space := Pi.single i 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have hd : drop i e = 0 := by
    ext j
    exact Pi.single_eq_of_ne (Fin.succAbove_ne i j) _
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨i, -e, ?_, by rw [norm_neg, he], by rw [map_neg]; exact neg_pos.mpr h⟩
    ext j
    change -(drop i e j) = 0
    rw [hd]
    simp
  · exact ⟨i, e, hd, he, h⟩

/-- Lift a horizontal displacement without increasing the maximum norm. -/
private theorem lift_offset {i : Fin 3} {z : Space} {u : Fin 2 → ℝ} {t : ℝ}
    (hu : u ∈ Metric.ball (drop i z) t) :
    ∃ w : Space, ‖w‖ ≤ t ∧ drop i w = u - drop i z := by
  let w : Space := i.insertNth (α := fun _ => ℝ) 0 (u - drop i z)
  have hd : drop i w = u - drop i z := by
    ext j
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ _ j
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have ht := (norm_nonneg _).trans hu.le
  refine ⟨w, (pi_norm_le_iff_of_nonneg ht).mpr fun j => ?_, hd⟩
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
  · rw [h]
    simpa only [w, Fin.insertNth_apply_same, norm_zero] using ht
  · rw [h]
    change ‖drop i w k‖ ≤ t
    rw [hd]
    exact (pi_norm_le_iff_of_nonneg ht).mp hu.le k

/-- Strict differentiability gives a common linear approximation for all
pairs in a neighborhood, so both endpoints can be estimated at every center. -/
private theorem endpoint_estimate {g : Space → ℝ} {L : Space →L[ℝ] ℝ}
    {z v w : Space} {s t : ℝ} (hz : g z = 0) (ha : 0 < L v)
    (hdist : ‖s • v + w‖ ≤ 2 * t) (hLw : ‖L‖ * ‖w‖ ≤ L v / 4 * t)
    (h : ‖g (z + (s • v + w)) - g z - L (z + (s • v + w) - z)‖ ≤
      L v / 4 * ‖z + (s • v + w) - z‖) :
    |g (z + (s • v + w)) - s * L v| ≤ 3 / 4 * (L v * t) := by
  have h2 : |L w| ≤ L v / 4 * t := (L.le_opNorm _).trans hLw
  rw [hz, sub_zero, add_sub_cancel_left, map_add, map_smul, smul_eq_mul,
    Real.norm_eq_abs] at h
  have h3 := h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The projection of a surface ball contains a plane ball of comparable
radius. One axis and one pair of constants work throughout a neighborhood. -/
theorem local_projection {D : Set Space} (hD : Regular D) {x : Space} (hx : x ∈ frontier D) :
    ∃ N ∈ 𝓝 x, ∃ (i : Fin 3) (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ z ∈ N ∩ frontier D, ∀ r : ℝ, 0 < r → r ≤ δ →
        Metric.ball (drop i z) (c * r) ⊆ drop i '' (frontier D ∩ Metric.ball z r) := by
  obtain ⟨g, U, hU, hg, -, hne, hside⟩ := hD.2 x hx
  set L := fderiv ℝ g x
  obtain ⟨i, v, hd, hv, ha⟩ := oriented_axis hne
  have hs : HasStrictFDerivAt g L x :=
    (hg.contDiffAt hU).hasStrictFDerivAt
      ((hg.contDiffAt hU).differentiableAt two_ne_zero).hasFDerivAt two_ne_zero
  obtain ⟨S, hS, happ⟩ := hs.approximates_deriv_on_nhds
    (c := Real.toNNReal (L v / 4)) (Or.inr (Real.toNNReal_pos.mpr (by positivity)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (interior_mem_nhds.mpr hU))
  let b := min 1 (L v / (4 * (‖L‖ + 1)))
  have hb : 0 < b := lt_min one_pos (by positivity)
  have hbL : ‖L‖ * b ≤ L v / 4 := by
    calc ‖L‖ * b ≤ (‖L‖ + 1) * (L v / (4 * (‖L‖ + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hb.le (by positivity)
      _ = L v / 4 := by
        have : 0 < ‖L‖ + 1 := by positivity
        field_simp
  refine ⟨Metric.ball x (ε / 2), Metric.ball_mem_nhds x (by positivity), i,
    b / 4, ε / 2, by positivity, by positivity, ?_⟩
  rintro z ⟨hz, hzf⟩ r hr hrε u hu
  have hz' := hball (Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hz)
  have hgz := zero_on_frontier hD.1 hg.continuousOn hside hz'.2 hzf
  have hsub : Metric.ball z r ⊆ Metric.ball x ε :=
    Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hz])
  let t := r / 4
  have ht : 0 < t := by unfold t; positivity
  rw [show b / 4 * r = b * t by unfold t; ring] at hu
  obtain ⟨w, hw, hdrop⟩ := lift_offset hu
  have hwt : ‖w‖ ≤ t := hw.trans (mul_le_of_le_one_left ht.le (min_le_left _ _))
  have hLw : ‖L‖ * ‖w‖ ≤ L v / 4 * t := by
    refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbL ht.le
  have ends (s : ℝ) (hs' : |s| = t) :
      ∃ p ∈ Metric.ball z r, drop i p = u ∧ (p ∈ D ↔ g p < 0) ∧
        |g p - s * L v| ≤ 3 / 4 * (L v * t) := by
    have hdist : ‖s • v + w‖ ≤ 2 * t := by
      have h1 := norm_add_le (s • v) w
      rw [norm_smul, Real.norm_eq_abs, hs', hv, mul_one] at h1
      linarith
    have hp : z + (s • v + w) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_comm, dist_self_add_right]
      exact hdist.trans_lt (by unfold t; linarith)
    have hloc := hball (hsub hp)
    refine ⟨_, hp, ?_, hside _ (interior_subset hloc.2), ?_⟩
    · change drop i z + (s • drop i v + drop i w) = u
      rw [hd, smul_zero, zero_add, hdrop, add_sub_cancel]
    · apply endpoint_estimate hgz ha hdist hLw
      have h := happ _ hloc.1 z hz'.1
      rwa [Real.coe_toNNReal _ (by positivity)] at h
  obtain ⟨p, hp, hpu, hpD, hpval⟩ := ends (-t) (by rw [abs_neg, abs_of_pos ht])
  obtain ⟨q, hq, hqu, hqD, hqval⟩ := ends t (abs_of_pos ht)
  have hat := mul_pos ha ht
  refine fiber_crossing hD.1 hp hpu (hpD.mpr ?_) hq hqu (fun hq' => ?_)
  · linarith [(abs_le.mp hpval).2]
  · linarith [(abs_le.mp hqval).1, hqD.mp hq']

/-- Uniform lower quadratic growth of actual surface area in maximum-norm balls
centered on a compact regular frontier. -/
theorem surface_lower {D : Set Space} (hD : Regular D) (hK : IsCompact (frontier D)) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ δ →
      c * r ^ 2 ≤ (surfaceMeasure (frontier D)).real (Metric.ball x r) := by
  refine hK.induction_on (p := fun S => ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ δ →
      c * r ^ 2 ≤ (surfaceMeasure (frontier D)).real (Metric.ball x r)) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · rintro S T hST ⟨c, δ, hc, hδ, hT⟩
    exact ⟨c, δ, hc, hδ, fun x hx => hT x (hST hx)⟩
  · rintro S T ⟨c, δ, hc, hδ, hS⟩ ⟨d, ε, hd, hε, hT⟩
    refine ⟨min c d, min δ ε, lt_min hc hd, lt_min hδ hε, ?_⟩
    rintro x (hx | hx) r hr hr'
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hS x hx r hr (le_min_iff.mp hr').1)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (hT x hx r hr (le_min_iff.mp hr').2)
  · intro x hx
    obtain ⟨N, hN, i, c, δ, hc, hδ, h⟩ := local_projection hD hx
    refine ⟨N ∩ frontier D, inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin,
      Real.pi * c ^ 2, δ, by positivity, hδ, ?_⟩
    intro z hz r hr hrδ
    refine le_trans (le_of_eq ?_) (lower_of_projection hD hK hr (mul_pos hc hr) (h z hz r hr hrδ))
    ring

/-- Bounded-domain form matching the hypotheses of `SurfaceGrowth.surface_growth`. -/
theorem surface_lower_bounded {D : Set Space} (hD : BoundedDomain D) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ δ →
      c * r ^ 2 ≤ (surfaceMeasure (frontier D)).real (Metric.ball x r) :=
  surface_lower hD.1
    (hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)

end QuarticField.AreaLower
end
