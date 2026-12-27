-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ExtremeScreen
public import QuarticField.GridTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.CorePatch
open GridSurface Critical RecoverSpin

variable {D : Set Space} {E : Domain} {R n s : ℕ} {x : Site}

/-- Agreement is required only on the open ball containing the fixed
cube and the local tests. There is no requirement outside that ball. -/
def Agrees (D : Set Space) (E : Domain) (R : ℕ) : Prop :=
  ∀ z ∈ Metric.ball (0 : Space) ((R : ℝ) + 6), z ∈ D ↔ z ∈ E.val

theorem agrees_of_inter (h :
    D ∩ Metric.ball 0 ((R : ℝ) + 6) = E.val ∩ Metric.ball 0 ((R : ℝ) + 6)) :
    Agrees D E R := by
  intro z hz
  have he := Set.ext_iff.mp h z
  simpa only [mem_inter_iff, hz, and_true] using he

/-- The extra unit permits the degenerate integer radius zero. -/
theorem cube_bound (hx : x ∈ cube n R) : ‖point n x‖ < (R : ℝ) + 1 := by
  have h := (mem_cube (Nat.succ_pos R) x).mp (Shifted.cube_mono (Nat.le_succ R) hx)
  simpa only [Nat.cast_succ] using h

theorem wrap_coord_eq (hs : 8 * (R + 6) < side s) (hx : x ∈ cube n R) :
    coord (wrap n s x) = x := by
  have he : (8 : ℝ) * ((R : ℝ) + 6) < (side s : ℝ) := by exact_mod_cast hs
  apply Infrared.position_wrap
  rw [QuarticField.chart, Metric.mem_ball, dist_zero_right]
  linarith [cube_bound hx, Nat.cast_nonneg (α := ℝ) R]

theorem near_in_ball (hx : x ∈ cube n R) (ha : mesh n ≤ 1)
    {z : Space} (hz : Surface.euclideanDist (point n x) z ≤ 2 * mesh n) :
    z ∈ Metric.ball (0 : Space) ((R : ℝ) + 6) := by
  rw [Metric.mem_ball]
  refine (dist_triangle z (point n x) 0).trans_lt ?_
  rw [dist_comm z (point n x), dist_zero_right]
  linarith only [cube_bound hx, ha, (Surface.euclidean_compare _ _).1.trans hz]

/-- Strict positivity on the entire active torus layer, with a single
mesh threshold. This also covers an empty frontier. -/
theorem mass_active (hs : closure E.val ⊆ QuarticField.chart s) :
    ∀ᶠ n in atTop, ∀ i : Torus n s,
      masses (frontier E.val) s n i ≠ 0 ↔ i ∈ active n s (frontier E.val) := by
  obtain ⟨c, _, hc, _, hb⟩ :=
    masses_bounds E.property (frontier_subset_closure.trans hs)
  filter_upwards [hb] with n hn i
  refine ⟨fun h => by_contradiction fun hi => h (masses_inactive hi), fun hi => ?_⟩
  exact ((mul_pos hc (pow_pos (mesh_pos n) 2)).trans_le (hn i hi).1).ne'

/-- The frontier is determined by the germ of the set at the point. -/
theorem Agrees.frontier_iff (h : Agrees D E R) {z : Space}
    (hz : z ∈ Metric.ball (0 : Space) ((R : ℝ) + 6)) :
    z ∈ frontier D ↔ z ∈ frontier E.val := by
  let U := Metric.ball (0 : Space) ((R : ℝ) + 6)
  have ho : IsOpen U := Metric.isOpen_ball
  have localEq : D =ᶠ[𝓝 z] E.val := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact h y hy
  have hi : z ∈ interior D ↔ z ∈ interior E.val :=
    ⟨localEq.mem_interior, localEq.symm.mem_interior⟩
  have he : U ∩ D = U ∩ E.val := by
    ext y
    exact and_congr_right fun hy => h y hy
  have hc : z ∈ closure D ↔ z ∈ closure E.val := by
    constructor
    · intro hd
      have hh : z ∈ closure (U ∩ D) := ho.inter_closure ⟨hz, hd⟩
      rw [he] at hh
      exact closure_mono inter_subset_right hh
    · intro hd
      have hh : z ∈ closure (U ∩ E.val) := ho.inter_closure ⟨hz, hd⟩
      rw [← he] at hh
      exact closure_mono inter_subset_right hh
  simp only [frontier, Set.mem_sdiff, hc, hi]

theorem Agrees.support_eq (h : Agrees D E R) {f : Test}
    (hf : tsupport f ⊆ Metric.ball 0 ((R : ℝ) + 6)) :
    tsupport f ∩ frontier D = tsupport f ∩ frontier E.val := by
  ext z
  exact and_congr_right fun hz => h.frontier_iff (hf hz)

theorem Agrees.site_iff (h : Agrees D E R) (hx : x ∈ cube n R) :
    x ∈ siteActive n (frontier E.val) ↔ x ∈ siteActive n (frontier D) := by
  have ha : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · rintro ⟨z, hz, hd⟩
    exact ⟨z, (h.frontier_iff (near_in_ball hx ha hd)).mpr hz, hd⟩
  · rintro ⟨z, hz, hd⟩
    exact ⟨z, (h.frontier_iff (near_in_ball hx ha hd)).mp hz, hd⟩

/-- The free core computed from a completion is identical at every mesh. -/
theorem Agrees.core_eq (h : Agrees D E R) (n : ℕ) :
    ExtremeScreen.core D R n = ExtremeScreen.core E.val R n := by
  ext x
  rw [ExtremeScreen.mem_core, ExtremeScreen.mem_core]
  refine and_congr_right fun hx => ?_
  have hx' : point n x ∈ Metric.ball (0 : Space) ((R : ℝ) + 6) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [cube_bound hx]
  exact and_congr (h _ hx') (not_congr (h.site_iff hx).symm)

/-- One threshold for the entire cube. Only the local frontier is used
to identify a nonzero mass, even when D is unbounded. -/
theorem Agrees.mass_iff (h : Agrees D E R) (hs : closure E.val ⊆ QuarticField.chart s)
    (large : 8 * (R + 6) < side s) :
    ∀ᶠ n in atTop, ∀ x ∈ cube n R,
      masses (frontier E.val) s n (wrap n s x) ≠ 0 ↔ x ∈ siteActive n (frontier D) := by
  filter_upwards [mass_active hs] with n hn x hx
  rw [hn, mem_active_iff, wrap_coord_eq large hx]
  exact h.site_iff hx

theorem Agrees.core_zero (h : Agrees D E R) (hs : closure E.val ⊆ QuarticField.chart s)
    (large : 8 * (R + 6) < side s) :
    ∀ᶠ n in atTop, ∀ x ∈ ExtremeScreen.core D R n,
      masses (frontier E.val) s n (wrap n s x) = 0 := by
  filter_upwards [h.mass_iff hs large] with n hn x hx
  obtain ⟨hc, _, hoff⟩ := ExtremeScreen.mem_core.mp hx
  exact by_contradiction fun hm => hoff ((hn x hc).mp hm)

theorem Agrees.local_pin (h : Agrees D E R) (hs : closure E.val ⊆ QuarticField.chart s)
    (large : 8 * (R + 6) < side s) :
    ∀ᶠ n in atTop, ∀ x ∈ exteriorSites (ExtremeScreen.core D R n), x ∈ cube n R →
      masses (frontier E.val) s n (wrap n s x) ≠ 0 := by
  filter_upwards [h.mass_iff hs large] with n hn x hx hc
  exact (hn x hc).mpr (ExtremeScreen.pin_layer hx hc).2

/-- Every one-site test of the fixed cube is supported inside the
observation ball, including on the coarsest mesh. -/
theorem spinTest_inside (hx : x ∈ cube n R) :
    spinTest n x ∈ regionTests (Metric.ball (0 : Space) ((R : ℝ) + 3)) := by
  intro y hy
  change y ∈ tsupport (spinBump n x : Space → ℝ) at hy
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall] at hy
  change dist y (point n x) ≤ mesh n / 2 at hy
  have ha : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [Metric.mem_ball]
  refine (dist_triangle y (point n x) 0).trans_lt ?_
  rw [dist_zero_right]
  linarith [cube_bound hx]

/-- For B touching a face of the cube, its pins on the far side of
that face are constants. Only coordinates inside the cube are read. -/
theorem pins_measurable (b : Bool) (R n : ℕ) (B : Finset Site) :
    Measurable[regionSigma (Metric.ball 0 ((R : ℝ) + 3))]
      (ExtremeScreen.localPins b n R B) := by
  let W := Metric.ball (0 : Space) ((R : ℝ) + 3)
  have ho : Measurable[regionSigma W] (observe W) := Measurable.of_comap_le le_rfl
  let g (u : Inside W) : Pins B := fun j =>
    if j.val ∈ cube n R then CommonTrace.reading W (spinTest n j.val) u / mesh n ^ 3
    else ExtremeScreen.extreme b n
  have hg : Measurable g := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j.val ∈ cube n R
    · simp only [g, ite_eq_left hj]
      exact (CommonTrace.measurable_reading _ _).div_const _
    · simp only [g, ite_eq_right hj]
      exact measurable_const
  have he : ExtremeScreen.localPins b n R B = g ∘ observe W := by
    funext X j
    by_cases hj : j.val ∈ cube n R
    · simp only [ExtremeScreen.localPins, g, Function.comp_apply, ite_eq_left hj]
      exact congrArg (· / mesh n ^ 3) (CommonTrace.reading_observe (spinTest_inside hj) X).symm
    · simp [ExtremeScreen.localPins, g, hj]
  rw [he]
  exact hg.comp ho

theorem v_measurable (p : Parameters) (b : Bool) (D : Set Space) {F : Field → ℝ}
    (hf : Measurable F) (R n : ℕ) :
    Measurable[regionSigma (Metric.ball 0 ((R : ℝ) + 3))] (ExtremeScreen.v p b D F R n) :=
  (MixIntegral.mean_measurable p n (ExtremeScreen.core D R n)
    ((ExtremeScreen.signed_meas b hf).comp (measurable_boxField _ _))).comp
    (pins_measurable b R n _)

theorem eventually_v_measurable (p : Parameters) (b : Bool) (D : Set Space) {F : Field → ℝ}
    (hf : Measurable F) (R : ℕ) :
    ∀ᶠ n in atTop,
      Measurable[regionSigma (Metric.ball 0 ((R : ℝ) + 3))] (ExtremeScreen.v p b D F R n) :=
  Eventually.of_forall (v_measurable p b D hf R)

theorem Agrees.v_eq (h : Agrees D E R) (p : Parameters) (b : Bool) (F : Field → ℝ) (n : ℕ) :
    ExtremeScreen.v p b D F R n = ExtremeScreen.v p b E.val F R n := by
  unfold ExtremeScreen.v
  rw [h.core_eq n]

/-- The agreement required for a finite selection from a common test family. -/
theorem Agrees.shared (h : Agrees D E R) {d : ℕ} {f : ℕ → Test} {j : Fin d → ℕ}
    (hf : ∀ i, tsupport (f (j i)) ⊆ Metric.ball 0 ((R : ℝ) + 6)) :
    ∀ i, tsupport (f (j i)) ∩ frontier D = tsupport (f (j i)) ∩ frontier E.val :=
  fun i => h.support_eq (hf i)

end QuarticField.CorePatch
end
