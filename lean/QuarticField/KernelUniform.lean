-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicPass
public import QuarticField.ImageMajorant
public import QuarticField.CommonMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Real

theorem copies : Images := ⟨point_images,image_majorant⟩
def band (s : ℕ) := {x : Space | 0 < ‖x‖ ∧ ‖x‖ ≤ (side s:ℝ)/2}

variable {s : ℕ} {x : Space}

theorem approach (h : Integrated) (hx : x ∈ band s) :
    Tendsto (fun n => lattice n s (Recenter.offset n x)) atTop (𝓝 (periodized s x)) :=
  period_limit h copies tendsto_id hx.1 (hx.2.trans_lt (lt_add_of_pos_right _ (by norm_num)))
    (point_approx x)

theorem rounded_limit {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    {y : ℕ → Space} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun j => point (a j) (Recenter.offset (a j) (y j))) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := (Cut.mesh_small.comp ha).add (tendsto_iff_dist_tendsto_zero.mp hy)
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) (fun j => ?_)
  exact (dist_triangle _ (y j) x).trans
    (add_le_add_left (by rw [dist_comm]; exact Recenter.close _ _) _)

/-- Continuous dependence on displacement at every nonzero shortest
representative, including a representative on a face. -/
theorem continuous_band (h : Integrated) (s : ℕ) :
    ContinuousOn (periodized s) (band s) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro u a hu
  have choose_mesh (j : ℕ) : ∃ b : ℕ, j ≤ b ∧
      dist (lattice b s (Recenter.offset b (u j).val)) (periodized s (u j).val) < Mesh.tol j :=
    ((eventually_ge_atTop j).and (Metric.tendsto_nhds.mp (approach h (u j).property)
      _ (Mesh.tol_pos j))).exists
  choose b hb he using choose_mesh
  have hh : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  have ht := period_limit h copies hh a.property.1
    (a.property.2.trans_lt (lt_add_of_pos_right _ (by norm_num)))
    (rounded_limit hh (continuous_subtypeVal.continuousAt.tendsto.comp hu))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
    Mesh.tol_zero.eventually (gt_mem_nhds (half_pos hε))] with j hj h'
  refine (dist_triangle _ (lattice (b j) s (Recenter.offset (b j) (u j).val)) _).trans_lt ?_
  rw [dist_comm]
  exact (add_lt_add ((he j).trans h') hj).trans_eq (add_halves _)

/-- Compactness upgrades the moving-point limit to uniform convergence
on the whole set of separated lattice displacements. -/
theorem uniform (h : Integrated) (s : ℕ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : Site, r ≤ ‖point n z‖ → ‖point n z‖ ≤ (side s:ℝ)/2 →
      |lattice n s z - periodized s (point n z)| ≤ ε := by
  by_contra hh
  have bad := not_eventually.mp hh
  push Not at bad
  obtain ⟨σ,hσ,hu⟩ := extraction_of_frequently_atTop bad
  choose z hz hlo hbad using hu
  let x := fun j => point (σ j) (z j)
  let K := Metric.closedBall (0:Space) ((side s:ℝ)/2) ∩ {y | r ≤ ‖y‖}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hK (j) : x j ∈ K := by
    exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hlo j,hz j⟩
  have sub : K ⊆ band s := by
    rintro y ⟨h₁,h₂⟩
    rw [Metric.mem_closedBall,dist_zero_right] at h₁
    exact ⟨hr.trans_le h₂,h₁⟩
  obtain ⟨y,hy,ρ,hρ,lim⟩ := hc.tendsto_subseq hK
  have ht := period_limit h copies (hσ.tendsto_atTop.comp hρ.tendsto_atTop) (sub hy).1
    ((sub hy).2.trans_lt (lt_add_of_pos_right _ (by norm_num))) (u := z ∘ ρ) lim
  have hlim : Tendsto (x ∘ ρ) atTop (𝓝[band s] y) :=
    tendsto_inf.mpr ⟨lim,tendsto_principal.mpr (Eventually.of_forall fun j => sub (hK (ρ j)))⟩
  have ht' := (continuous_band h s y (sub hy)).tendsto.comp hlim
  have hl := (ht.sub ht').abs
  rw [sub_self,abs_zero] at hl
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact (hbad (ρ j)).not_ge hj.le

end Heat

end QuarticField
end
