-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchCompact
public import QuarticField.JetHilbert
public import QuarticField.PointEval
public import QuarticField.HighMass
public import QuarticField.QuantitativePair
public import QuarticField.ApproxMoment
public import QuarticField.SpinApprox
public import QuarticField.LatticeIntegral
public import QuarticField.TiltIdentity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Patch
open TopologicalSpace Critical PeriodicMass
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {p : Parameters} {n s d : ℕ}

def sampleWeight (d n : ℕ) (i : ↥(cube n (d+1))) := pointEval d (point n i.val)
def sampled (d n s : ℕ) (φ : Torus n s → ℝ) (i : ↥(cube n (d+1))) :=
  mesh n ^ 3 * φ (wrap n s i.val)

theorem sampled_meas (d n s : ℕ) : Measurable (sampled d n s) :=
  Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply (wrap n s i.val))

/-- The same torus site may occur repeatedly on a large test patch.
The sum is over the original lattice sites in the patch. -/
theorem projected_sum (d : ℕ) (φ : Torus n s → ℝ) :
    projected d (torusField n s φ) =
      ∑ i : ↥(cube n (d+1)), sampled d n s φ i • sampleWeight d n i := by
  have h := reader_eq d ⟨torusField n s φ,(Evaluation.torus_atomic n s φ).local⟩
  unfold projected
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := entry_surjective d v
  rw [read_entry,_root_.sum_apply]
  let g := fun z => f.val (point n z) * φ (wrap n s z)
  have hm (z : Site) (hz : z ∉ cube n (d+1)) : g z = 0 := by
    have hf : f.val (point n z) = 0 := by
      by_contra he
      have hb := (mem_tests.mp f.property) (subset_tsupport _ he)
      rw [Metric.mem_closedBall,dist_zero_right] at hb
      apply hz
      exact (mem_cube (Nat.succ_pos d) _).mpr (by push_cast; linarith)
    simp [g,hf]
  change mesh n^3 * (∑' z, g z) = _
  rw [tsum_eq_sum hm,← Finset.sum_coe_sort,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mesh n ^ 3 * g i.val =
    sampled d n s φ i * pointEval d (point n i.val) (entry d f)
  rw [pointEval_entry]
  unfold sampled g
  ring

/-- Uniform finite-rank approximation of the actual torus fields in
the norm of the local dual. A finite net of point evaluations works
at every mesh. Positivity of the pair function controls the error
even when the signs of the vectors vary. -/
theorem fixed_approximation (h : ReferencePair.Bound p) (m : ℝ) (s d : ℕ) :
    let μ := fun n => (torusState {p with mass := m,field := 0} n s).map (projected d)
    ∃ C, 0 < C ∧ ApproxMoment μ C := by
  obtain ⟨H,g,i,c,⟨e⟩⟩ := dual_hilbert d
  obtain ⟨C,hC,hpair⟩ := ReferencePair.quantitative_pair h m s (d+1)
  let K := pointEval d '' Metric.closedBall (0:Space) ((d:ℝ)+1)
  have hk : IsCompact K := (isCompact_closedBall _ _).image (continuous_pointEval d)
  obtain ⟨M,hM,approx⟩ := HilbertSpin.approximation (H := H) (E := Dual d) (K := K) e hk hC
  refine ⟨M,hM,fun δ hδ => ?_⟩
  obtain ⟨V,hV,couple⟩ := approx δ hδ
  refine ⟨V,hV,?_⟩
  filter_upwards [hpair] with n hn
  have hv (j : ↥(cube n (d+1))) : sampleWeight d n j ∈ K := by
    refine ⟨point n j.val,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa using ((mem_cube (Nat.succ_pos d) _).mp j.property).le
  obtain ⟨ν,hfst,hrest⟩ := couple _ _ (torus p s n m) (sampled d n s) (sampleWeight d n)
    (sampled_meas _ _ _) hn.1 hn.2.1 hn.2.2 hv
  refine ⟨ν,?_,hrest⟩
  rw [hfst]
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [torusState]
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map (projected_meas d) (measurable_torusField _ _)]
  simp only [Function.comp_def,projected_sum,torus]

theorem fixed_tight (h : ReferencePair.Bound p) (m : ℝ) (s : ℕ) :
    Tight (fun n => torusState {p with mass := m,field := 0} n s) := by
  intro d ε he
  obtain ⟨C,hC,hμ⟩ := fixed_approximation h m s d
  obtain ⟨K,hK,hb⟩ := (ApproxTight.of_moment hC hμ).compact ε he
  refine ⟨K,hK,Eventually.of_forall fun n => ?_⟩
  have hh := hb n
  rwa [ProbabilityMeasure.toMeasure_map,Measure.map_apply (projected_meas d)
    hK.measurableSet.compl] at hh

theorem subsequence_limits (h : ReferencePair.Bound p) : ReferencePair.SubsequenceLimits p := by
  intro m s σ hσ
  refine subseq (P := fun n => torusState {p with mass := m,field := 0} (σ n) s)
    (fun _ => Evaluation.torus_law _ _ _) ?_
  intro d ε he
  obtain ⟨K,hK,hb⟩ := fixed_tight h m s d ε he
  exact ⟨K,hK,hσ.tendsto_atTop.eventually hb⟩

end Patch

end QuarticField
end
