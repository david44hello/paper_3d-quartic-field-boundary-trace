-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace QuarticField

namespace SurfaceGrowth

/-- A patch on which two coordinates give a Lipschitz inverse
has Hausdorff dimension at most two. -/
theorem chart_dimH_le {N : Set Space} {i : Fin 3} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ N, ∀ z ∈ N, dist y z ≤ K * dist (drop i y) (drop i z)) :
    dimH N ≤ 2 := by
  let g := Function.invFunOn (drop i) N
  have hinv (y) (hy : y ∈ N) : g (drop i y) = y := by
    have hex : ∃ z ∈ N, drop i z = drop i y := ⟨y, hy, rfl⟩
    have hd := h _ (Function.invFunOn_mem hex) y hy
    rw [Function.invFunOn_eq hex, dist_self, mul_zero] at hd
    exact dist_le_zero.mp hd
  have hlip : LipschitzOnWith K.toNNReal g (drop i '' N) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hinv y hy, hinv z hz, Real.coe_toNNReal K hK]
    exact h y hy z hz
  calc
    dimH N ≤ dimH (g '' (drop i '' N)) :=
      dimH_mono fun y hy => ⟨drop i y, ⟨y, hy, rfl⟩, hinv y hy⟩
    _ ≤ dimH (drop i '' N) := hlip.dimH_image_le
    _ ≤ dimH (univ : Set (Fin 2 → ℝ)) := dimH_mono (subset_univ _)
    _ = 2 := by rw [Real.dimH_univ_eq_finrank, Module.finrank_pi, Fintype.card_fin, Nat.cast_two]

end SurfaceGrowth

/-- Countably many regular charts suffice even for an unbounded domain. -/
theorem Regular.frontier_dimH_le {D : Set Space} (hD : Regular D) :
    dimH (frontier D) ≤ 2 := by
  have local_bound (x) (hx : x ∈ frontier D) :
      ∃ N ∈ 𝓝 x, dimH (N ∩ frontier D) ≤ 2 := by
    obtain ⟨N, hN, i, K, hK, h⟩ := SurfaceGrowth.local_chart hD hx
    exact ⟨N, hN, SurfaceGrowth.chart_dimH_le hK h⟩
  choose! N hN hdim using local_bound
  obtain ⟨t, ht, htD, hcov⟩ := isClosed_frontier.isLindelof.elim_nhds_subcover N hN
  have := ht.to_subtype
  have hsub : frontier D ⊆ ⋃ x : t, N x.val ∩ frontier D := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxy, hy⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun x => hdim _ (htD _ x.property)

theorem Regular.frontier_null {D : Set Space} (hD : Regular D) :
    volume (frontier D) = 0 := by
  have h : dimH (frontier D) < ((3 : ℝ≥0) : ℝ≥0∞) :=
    hD.frontier_dimH_le.trans_lt (by norm_num)
  rw [← hausdorffMeasure_pi_real, Fintype.card_fin]
  simpa using hausdorffMeasure_of_dimH_lt h

theorem Domain.frontier_null (D : Domain) : volume (frontier D.val) = 0 :=
  D.property.1.frontier_null

private theorem frontier_collar_finite (D : Domain) :
    volume (Metric.cthickening 1 (frontier D.val)) < ∞ := by
  have hK : IsCompact (frontier D.val) :=
    D.property.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hK.cthickening.measure_lt_top

/-- The closed collars used to support the gluing remainder have
vanishing bulk volume as the width tends to zero. -/
theorem Domain.volume_cthickening_frontier (D : Domain) :
    Tendsto (fun r => volume (Metric.cthickening r (frontier D.val))) (𝓝 0) (𝓝 0) := by
  have h := tendsto_measure_cthickening_of_isClosed
    ⟨1, zero_lt_one, (frontier_collar_finite D).ne⟩ isClosed_frontier
  rwa [D.frontier_null] at h

theorem Domain.volume_thickening_frontier (D : Domain) :
    Tendsto (fun r => volume (Metric.thickening r (frontier D.val))) (𝓝[>] 0) (𝓝 0) := by
  have hfin : volume (Metric.thickening 1 (frontier D.val)) < ∞ :=
    (measure_mono (Metric.thickening_subset_cthickening _ _)).trans_lt (frontier_collar_finite D)
  have h := tendsto_measure_thickening_of_isClosed ⟨1, zero_lt_one, hfin.ne⟩ isClosed_frontier
  rwa [D.frontier_null] at h

end QuarticField
end
