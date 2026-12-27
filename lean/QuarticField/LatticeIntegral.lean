-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Recentering

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

private def latticeCell (n : ℕ) (i : Site) : Set Space :=
  Set.univ.pi fun k => Ico (point n i k) (point n i k + mesh n)

private theorem mem_latticeCell (n : ℕ) (i : Site) (x : Space) :
    x ∈ latticeCell n i ↔ Recenter.offset n x = i := by
  simp only [latticeCell, Set.mem_pi, mem_univ, forall_const, mem_Ico, funext_iff,
    Recenter.offset, Int.floor_eq_iff, le_div_iff₀' (mesh_pos n), div_lt_iff₀' (mesh_pos n),
    point, mul_add, mul_one]

private theorem volume_latticeCell (n : ℕ) (i : Site) :
    volume (latticeCell n i) = ENNReal.ofReal (mesh n) ^ 3 := by
  rw [latticeCell, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

/-- Each half-open cell contributes its volume times its lower-corner value.
Only finitely many cells have a nonzero sample at a fixed mesh. -/
private theorem lattice_step_integral {f : Space → ℝ} (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (fun x => f (point n (Recenter.offset n x))) ∧
    (∫ x, f (point n (Recenter.offset n x))) = mesh n ^ 3 * ∑' i : Site, f (point n i) := by
  obtain ⟨S, hS⟩ := Evaluation.sites_finite n hc.isCompact
  have hz (i : Site) (hi : i ∉ S) : f (point n i) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hi (hS i h)
  let term (i : Site) := (latticeCell n i).indicator (fun _ => f (point n i))
  have hm (i) : MeasurableSet (latticeCell n i) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have hi (i) (_ : i ∈ S) : Integrable (term i) := by
    apply (integrable_indicator_iff (hm i)).mpr
    exact integrableOn_const (by rw [volume_latticeCell]; finiteness)
  have he : (fun x => f (point n (Recenter.offset n x))) = fun x => ∑ i ∈ S, term i x := by
    funext x
    simp only [term, Set.indicator, mem_latticeCell, Finset.sum_ite_eq]
    split
    · rfl
    · exact hz _ ‹_›
  rw [he, integral_finsetSum _ hi, tsum_eq_sum hz, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun i _ => ?_⟩
  unfold term
  rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, Measure.real,
    volume_latticeCell, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mesh_pos n).le]

/-- Mesh quadrature for continuous compactly supported functions, including
products of a test with a continuous weight. -/
theorem lattice_integral_of_hasCompactSupport {f : Space → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => mesh n ^ 3 * ∑' i : Site, f (point n i)) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  let K := Metric.closedBall (0 : Space) (1 + R)
  have hb : Integrable (K.indicator (fun _ => M)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hd (n : ℕ) (x : Space) :
      ‖f (point n (Recenter.offset n x))‖ ≤ K.indicator (fun _ => M) x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hM _
    have hz : point n (Recenter.offset n x) ∉ tsupport f := by
      intro h
      have hm : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact hx (Metric.mem_closedBall.mpr ((dist_triangle _ (point n (Recenter.offset n x)) _).trans
        (add_le_add ((Recenter.close n x).trans hm) (Metric.mem_closedBall.mp (hR h)))))
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hz, norm_zero]
  have ht (x : Space) : Tendsto (fun n => point n (Recenter.offset n x)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    exact (Recenter.close n x).trans_lt hn
  have hlim : Tendsto (fun n => ∫ x, f (point n (Recenter.offset n x))) atTop (𝓝 (∫ x, f x)) :=
    tendsto_integral_of_dominated_convergence _ (fun n =>
      (lattice_step_integral hc n).1.aestronglyMeasurable) hb
      (fun n => ae_of_all _ (hd n)) (ae_of_all _ fun x => (hf.tendsto x).comp (ht x))
  exact hlim.congr' (Eventually.of_forall fun n => (lattice_step_integral hc n).2)

theorem lattice_integral (f : Test) :
    Tendsto (fun n => mesh n ^ 3 * ∑' i : Site, f (point n i)) atTop (𝓝 (∫ x, f x)) :=
  lattice_integral_of_hasCompactSupport f.continuous f.hasCompactSupport

/-- Restricting to the open cube is exact at every mesh under the support hypothesis. -/
theorem lattice_tsum_eq_sum_cube {f : Space → ℝ} {R : ℕ}
    (hs : tsupport f ⊆ Metric.ball 0 (R : ℝ)) (n : ℕ) :
    (∑' i : Site, f (point n i)) = ∑ i ∈ cube n R, f (point n i) := by
  refine tsum_eq_sum fun i hi => image_eq_zero_of_notMem_tsupport fun h => hi ?_
  have hlt := hs h
  rw [Metric.mem_ball, dist_zero_right] at hlt
  have hR : 0 < R := by exact_mod_cast (norm_nonneg _).trans_lt hlt
  exact (mem_cube hR i).mpr hlt

theorem lattice_integral_cube (f : Test) {R : ℕ} (hs : tsupport f ⊆ Metric.ball 0 (R : ℝ)) :
    Tendsto (fun n => mesh n ^ 3 * ∑ i ∈ cube n R, f (point n i)) atTop (𝓝 (∫ x, f x)) := by
  refine (lattice_integral f).congr' (Eventually.of_forall fun n => ?_)
  rw [lattice_tsum_eq_sum_cube hs]

/-- The order of the factors matches the lattice field on the left and
integration against the signed test weight on the right. -/
theorem lattice_integral_mul (f : Test) {g : Space → ℝ} (hg : Continuous g) :
    Tendsto (fun n => mesh n ^ 3 * ∑' i : Site, f (point n i) * g (point n i))
      atTop (𝓝 (∫ x, g x * f x)) := by
  rw [show (fun x => g x * f x) = (fun x => f x * g x) from funext fun x => mul_comm _ _]
  exact lattice_integral_of_hasCompactSupport (f.continuous.mul hg) f.hasCompactSupport.mul_right

/-- The subtype sum used by box fields. -/
theorem lattice_integral_cube_subtype (f : Test) {R : ℕ}
    (hs : tsupport f ⊆ Metric.ball 0 (R : ℝ)) :
    Tendsto (fun n => mesh n ^ 3 * ∑ i : ↥(cube n R), f (point n i.val))
      atTop (𝓝 (∫ x, f x)) := by
  refine (lattice_integral_cube f hs).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (mesh n ^ 3 * ·) (Finset.sum_coe_sort (cube n R) (fun i => f (point n i))).symm

end QuarticField
end
