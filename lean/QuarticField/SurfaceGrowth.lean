-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SharpEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace QuarticField.SurfaceGrowth
open QuarticField.SharpEnergy (Growth)

/-! ## Forgetting one coordinate -/

/-- The two coordinates other than i. -/
def drop (i : Fin 3) (y : Space) : Fin 2 → ℝ := fun j => y (i.succAbove j)

theorem drop_dist (i : Fin 3) (y z : Space) : dist (drop i y) (drop i z) ≤ dist y z :=
  (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist y z (i.succAbove j)

theorem dist_split (i : Fin 3) (y z : Space) :
    dist y z ≤ max |y i - z i| (dist (drop i y) (drop i z)) := by
  refine (dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))).mpr fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
  · rw [h, Real.dist_eq]
    exact le_max_left _ _
  · rw [h]
    exact le_max_of_le_right (dist_le_pi_dist (drop i y) (drop i z) k)

/-- A linear form controls one coordinate by its value and the other two. -/
theorem linear_axis (L : Space →L[ℝ] ℝ) (i : Fin 3) (y z : Space) :
    |L (Pi.single i 1)| * |y i - z i| ≤ |L (y - z)| + ‖L‖ * dist (drop i y) (drop i z) := by
  have hd : y - z = (y i - z i) • (Pi.single i 1 : Space) + Function.update (y - z) i 0 := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have he : ‖Function.update (y - z) i 0‖ ≤ dist (drop i y) (drop i z) := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
    · rw [h]; simp
    · rw [h, Function.update_of_ne (Fin.succAbove_ne i k), Pi.sub_apply, ← dist_eq_norm]
      exact dist_le_pi_dist (drop i y) (drop i z) k
  have hL : L (y - z) = (y i - z i) * L (Pi.single i 1) + L (Function.update (y - z) i 0) := by
    conv_lhs => rw [hd]
    rw [map_add, map_smul, smul_eq_mul]
  have h1 : |L (Function.update (y - z) i 0)| ≤ ‖L‖ * dist (drop i y) (drop i z) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have h2 : L (Pi.single i 1) * (y i - z i)
      = L (y - z) - L (Function.update (y - z) i 0) := by rw [hL]; ring
  rw [← abs_mul, h2]
  exact (abs_sub _ _).trans (by linarith)

/-- On a level set the coordinate with nonzero derivative is controlled by the others. -/
theorem graph_dist {L : Space →L[ℝ] ℝ} {i : Fin 3} (ha : L (Pi.single i 1) ≠ 0) {y z : Space}
    (h : |L (y - z)| ≤ |L (Pi.single i 1)| / 2 * dist y z) :
    dist y z ≤ (2 * ‖L‖ / |L (Pi.single i 1)| + 1) * dist (drop i y) (drop i z) := by
  have hp : 0 < |L (Pi.single i 1)| := abs_pos.mpr ha
  have h1 := linear_axis L i y z
  have h2 := dist_split i y z
  have hδ : 0 ≤ dist (drop i y) (drop i z) := dist_nonneg
  have hq : 0 ≤ 2 * ‖L‖ / |L (Pi.single i 1)| := by positivity
  generalize dist (drop i y) (drop i z) = δ at *
  generalize |y i - z i| = t at *
  generalize dist y z = e at *
  generalize |L (Pi.single i 1)| = a at *
  rcases le_total t δ with ht | ht
  · rw [max_eq_right ht] at h2
    nlinarith [mul_nonneg hq hδ]
  · rw [max_eq_left ht] at h2
    have h3 : a * t ≤ 2 * ‖L‖ * δ := by nlinarith
    have h4 : t ≤ 2 * ‖L‖ / a * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    linarith

/-! ## The defining function near a boundary point -/

theorem zero_on_frontier {D U : Set Space} {g : Space → ℝ} (hD : IsOpen D)
    (hg : ContinuousOn g U) (hside : ∀ y ∈ U, y ∈ D ↔ g y < 0) {y : Space}
    (hy : y ∈ interior U) (hf : y ∈ frontier D) : g y = 0 := by
  have hn : U ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
  rw [hD.frontier_eq] at hf
  refine le_antisymm ?_ (not_lt.mp fun h => hf.2 ((hside y (interior_subset hy)).mpr h))
  by_contra hpos
  have h1 : ∀ᶠ w in 𝓝 y, 0 < g w :=
    (hg.continuousAt hn).eventually (lt_mem_nhds (not_le.mp hpos))
  obtain ⟨w, hwD, hw, hwU⟩ := ((mem_closure_iff_frequently.mp hf.1).and_eventually
    (h1.and hn)).exists
  exact lt_asymm hw ((hside w hwU).mp hwD)

theorem exists_axis {L : Space →L[ℝ] ℝ} (hL : L ≠ 0) : ∃ i, L (Pi.single i 1) ≠ 0 := by
  by_contra h
  push Not at h
  refine hL (ContinuousLinearMap.coe_injective (LinearMap.pi_ext fun i t => ?_))
  have ht : (Pi.single i t : Space) = t • (Pi.single i 1 : Space) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp [ht, h i]

/-- Near a boundary point, two of the coordinates are a bilipschitz chart. -/
theorem local_chart {D : Set Space} (hD : Regular D) {x : Space} (hx : x ∈ frontier D) :
    ∃ N ∈ 𝓝 x, ∃ (i : Fin 3) (K : ℝ), 0 ≤ K ∧ ∀ y ∈ N ∩ frontier D, ∀ z ∈ N ∩ frontier D,
      dist y z ≤ K * dist (drop i y) (drop i z) := by
  obtain ⟨g, U, hU, hg, -, hne, hside⟩ := hD.2 x hx
  obtain ⟨i, hi⟩ := exists_axis hne
  have hs : HasStrictFDerivAt g (fderiv ℝ g x) x :=
    (hg.contDiffAt hU).hasStrictFDerivAt
      ((hg.contDiffAt hU).differentiableAt two_ne_zero).hasFDerivAt two_ne_zero
  have hp : 0 < |fderiv ℝ g x (Pi.single i 1)| := abs_pos.mpr hi
  obtain ⟨s, hsx, happ⟩ := hs.approximates_deriv_on_nhds
    (c := Real.toNNReal (|fderiv ℝ g x (Pi.single i 1)| / 2))
    (Or.inr (Real.toNNReal_pos.mpr (half_pos hp)))
  refine ⟨s ∩ interior U, inter_mem hsx (interior_mem_nhds.mpr hU), i,
    2 * ‖fderiv ℝ g x‖ / |fderiv ℝ g x (Pi.single i 1)| + 1, by positivity, ?_⟩
  rintro y ⟨⟨hys, hyU⟩, hyf⟩ z ⟨⟨hzs, hzU⟩, hzf⟩
  refine graph_dist hi ?_
  have h := happ y hys z hzs
  rw [zero_on_frontier hD.1 hg.continuousOn hside hyU hyf,
    zero_on_frontier hD.1 hg.continuousOn hside hzU hzf, sub_zero, zero_sub, norm_neg,
    Real.norm_eq_abs, Real.coe_toNNReal _ (half_pos hp).le, ← dist_eq_norm] at h
  exact h

/-! ## Area of a graph and compactness -/

/-- Euclidean Hausdorff area of a set given in the coordinates of the maximum norm. -/
def area (S : Set Space) : ℝ≥0∞ :=
  (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3)))
    ((fun x => (fun i => x i : Space)) ⁻¹' S)

theorem area_mono {S T : Set Space} (h : S ⊆ T) : area S ≤ area T :=
  measure_mono (preimage_mono h)

theorem area_union (S T : Set Space) : area (S ∪ T) ≤ area S + area T := by
  rw [area, preimage_union]
  exact measure_union_le _ _

theorem plane_area : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) = volume := by
  rw [← hausdorffMeasure_pi_real, Fintype.card_fin, Nat.cast_two]

theorem chart_area {N : Set Space} {i : Fin 3} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ N, ∀ z ∈ N, dist y z ≤ K * dist (drop i y) (drop i z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (N ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0,
      LipschitzWith C (WithLp.toLp 2 : Space → EuclideanSpace ℝ (Fin 3)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 _⟩
  have hinv : ∀ y ∈ N, Function.invFunOn (drop i) N (drop i y) = y := by
    intro y hy
    have hex : ∃ w ∈ N, drop i w = drop i y := ⟨y, hy, rfl⟩
    have h1 := h _ (Function.invFunOn_mem hex) y hy
    rw [Function.invFunOn_eq hex, dist_self, mul_zero] at h1
    exact dist_le_zero.mp h1
  have hlip : LipschitzOnWith (C * K.toNNReal)
      (fun u => (WithLp.toLp 2 (Function.invFunOn (drop i) N u) : EuclideanSpace ℝ (Fin 3)))
      (drop i '' N) := by
    refine hC.comp_lipschitzOnWith (LipschitzOnWith.of_dist_le_mul ?_)
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hinv y hy, hinv z hz, Real.coe_toNNReal K hK]
    exact h y hy z hz
  refine ⟨((C * K.toNNReal : ℝ≥0) : ℝ) ^ 2 * 4, by positivity, fun x r hr => ?_⟩
  have hsub : (fun v : EuclideanSpace ℝ (Fin 3) => (fun i => v i : Space)) ⁻¹'
      (N ∩ Metric.ball x r) ⊆
      (fun u => (WithLp.toLp 2 (Function.invFunOn (drop i) N u) : EuclideanSpace ℝ (Fin 3))) ''
        (drop i '' (N ∩ Metric.ball x r)) := by
    intro v hv
    refine ⟨_, ⟨_, hv, rfl⟩, ?_⟩
    simp only [hinv _ hv.1]
  have hball : drop i '' (N ∩ Metric.ball x r) ⊆ Metric.ball (drop i x) r := by
    rintro _ ⟨y, hy, rfl⟩
    exact (drop_dist i y x).trans_lt hy.2
  calc area (N ∩ Metric.ball x r)
      ≤ ((C * K.toNNReal : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
          Measure.hausdorffMeasure 2 (drop i '' (N ∩ Metric.ball x r)) :=
        (measure_mono hsub).trans
          ((hlip.mono (image_mono inter_subset_left)).hausdorffMeasure_image_le zero_le_two)
    _ ≤ ((C * K.toNNReal : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal ((2 * r) ^ 2) := by
        gcongr
        rw [plane_area]
        refine (measure_mono hball).trans (le_of_eq ?_)
        rw [Real.volume_pi_ball _ hr, Fintype.card_fin]
    _ = ENNReal.ofReal (((C * K.toNNReal : ℝ≥0) : ℝ) ^ 2 * 4 * r ^ 2) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

theorem frontier_area {D : Set Space} (hD : BoundedDomain D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (frontier D ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2) := by
  have hc : IsCompact (frontier D) :=
    hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have key : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (frontier D ∩ frontier D ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2) := by
    refine hc.induction_on (p := fun s => ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (s ∩ frontier D ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2)) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun x r _ => by simp [area]⟩
    · rintro s t hst ⟨A, hA, h⟩
      exact ⟨A, hA, fun x r hr => (area_mono (by gcongr)).trans (h x r hr)⟩
    · rintro s t ⟨A, hA, h⟩ ⟨B, hB, h'⟩
      refine ⟨A + B, add_nonneg hA hB, fun x r hr => ?_⟩
      rw [union_inter_distrib_right, union_inter_distrib_right, add_mul,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (area_union _ _).trans (add_le_add (h x r hr) (h' x r hr))
    · intro x hx
      obtain ⟨N, hN, i, K, hK, h⟩ := local_chart hD.1 hx
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, chart_area hK h⟩
  simpa only [inter_self] using key

/-- The surface measure of a ball centred anywhere is at most a constant times
the square of its radius. -/
theorem surface_growth {D : Set Space} (hD : BoundedDomain D) :
    ∃ A : ℝ, 0 ≤ A ∧ Growth (surfaceMeasure (frontier D)) A 0 := by
  obtain ⟨A, hA, h⟩ := frontier_area hD
  refine ⟨Real.pi / 4 * A, by positivity, fun x r _ hr => ?_⟩
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 3) => (fun i => v i : Space)) := by
    fun_prop
  have hS : MeasurableSet (Metric.ball x r ∩ frontier D) :=
    measurableSet_ball.inter isClosed_frontier.measurableSet
  rw [surfaceMeasure, Measure.restrict_apply measurableSet_ball, smul_apply,
    Measure.map_apply hm hS, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity),
    inter_comm]
  exact mul_le_mul_right (h x r hr) _

end QuarticField.SurfaceGrowth
end
