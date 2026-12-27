-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BoundedSmears

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridSurface
open Infrared SharpEnergy CommonTrace

variable {p : Parameters} {s : ℕ} {D : Domain} {K : Set Space} {Q T : State}
  {f : ℕ → Test} {γ : TraceMap} {b c : Space → ℝ} {Y Z : Field → ℝ}

namespace TraceSetup
variable (h : TraceSetup p s D K Q T)
include h

theorem smooth_realizes {family : Set State} (hT : T ∈ family) (hm : Measurable γ)
    (carry : Carries D.val family f γ) (i : ℕ) :
    Realizes p s D T (f i) (fun X => γ X i) := by
  refine ⟨(measurable_pi_apply i).comp hm,?_⟩
  intro U hu W ho hw
  obtain ⟨u,hg⟩ := both_sides D.property.1 (SurfaceGrowth.surface_growth D.property) (f i) U hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.2.1 W ho (inter_subset_right.trans hw))
  have shift : Tendsto (fun r => r + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun r => u (r+N),fun r => subset_inter (hg.1 _) (hN _ (Nat.le_add_left _ _)),
    (carry i U hu u hg T hT).comp shift,fun a ha ε he => ?_⟩
  have sm := smears_smooths D.property h.heat h.compact h.inside h.room h.small hg
  exact shift.eventually (tilted_probability h.compact h.dom h.spin h.bump h.zero sm
    (read (frontier_compact D.property) s (f i)) (read_measurable _ _ _) (read_torus _ _ _)
    a ha ε he)

theorem null_error (hb : Datum (frontier D.val) b) (hc : Datum (frontier D.val) c)
    (he : b =ᵐ[surfaceMeasure (frontier D.val)] c)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    let hS := frontier_compact D.property
    ∀ᶠ n in atTop, (torusState p n s).toMeasure.real
      {X | a < |read hS s b n X - read hS s c n X|} ≤ ε := by
  intro hS
  obtain ⟨H,_,hr⟩ := h.row_estimate
  obtain ⟨δ,hδ,hac⟩ := FieldTilt.uniform_ac h.bump h.zero hε
  have hz : areaSquare (frontier D.val) (b-c) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [he] with x hx
    simp [hx]
  have hl := (square_limit D.property h.chart_room (hb.sub hc)).const_mul H
  rw [hz,mul_zero] at hl
  filter_upwards [hr,hac,hl.eventually_lt_const (mul_pos hδ (pow_pos ha 2))] with n hn h' hs
  apply h'
  apply ENNReal.toReal_le_of_le_ofReal hδ.le
  refine (measure_mono ?_).trans ((chebyshev (read_measurable hS s (b-c) n).aemeasurable ha).trans ?_)
  · intro X hx
    change a ≤ |read hS s (b-c) n X|
    rw [read_sub]
    exact (show a < _ from hx).le
  · rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pow_pos ha 2)).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hδ.le]
    exact (hn _).trans (ENNReal.ofReal_le_ofReal hs.le)

/-- The trace depends only on the area equivalence class, even when the
chosen representatives differ at some lattice projection points. -/
theorem unique (hb : Datum (frontier D.val) b) (hc : Datum (frontier D.val) c)
    (he : b =ᵐ[surfaceMeasure (frontier D.val)] c)
    (hy : Realizes p s D T b Y) (hz : Realizes p s D T c Z) : Y =ᵐ[T.toMeasure] Z := by
  let g : Fin 2 → Space → ℝ := ![b,c]
  let A : Field → Fin 2 → ℝ := fun X => ![Y X,Z X]
  have hA : ∀ i, Realizes p s D T (g i) (fun X => A X i) := by
    intro i
    fin_cases i
    · exact hy
    · exact hz
  obtain ⟨_,_,ap⟩ := bounded_approximated hA (Or.inl rfl) isOpen_univ (subset_univ _)
  let F := fun z : Fin 2 → ℝ => min |z 0 - z 1| 1
  have hf : Continuous F := by unfold F; fun_prop
  have hb' (z) : |F z| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ F z from le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have h1 : ContinuousObservable (fun _ => 1) :=
    ⟨measurable_const,⟨1,fun _ => by simp⟩,fun _ _ _ _ _ => tendsto_const_nhds⟩
  have lim := JointTrace.product h.tilted.2 ap h1 hf hb'
  simp only [one_mul] at lim
  have hi : Integrable (fun X => F (A X)) T.toMeasure := by
    have hm : Measurable A := Measurable.of_eval fun i => (hA i).measurable
    exact Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hb' (A X))
  have hn (X) : 0 ≤ F (A X) := le_min (abs_nonneg _) zero_le_one
  have ze : (∫ X, F (A X) ∂T.toMeasure) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg hn)
    rw [zero_add]
    apply le_of_tendsto lim
    filter_upwards [h.null_error hb hc he (half_pos hε) (half_pos hε)] with n hn
    let S := frontier_compact D.property
    let E := {X | ε/2 < |read S s b n X - read S s c n X|}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      ((read_measurable _ _ _ _).sub (read_measurable _ _ _ _)).abs
    let μ := (torusState p n s).toMeasure
    have hi' := (integrable_const (μ := μ) (1:ℝ)).indicator hE
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
      le_min (abs_nonneg _) zero_le_one) ((integrable_const (ε/2)).add hi')
      (ae_of_all _ fun X => ?_)).trans ?_
    · change min |read S s b n X - read S s c n X| 1 ≤ ε/2 + E.indicator (fun _ => 1) X
      by_cases hx : X ∈ E
      · rw [indicator_of_mem hx]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left (half_pos hε).le)
      rw [indicator_of_notMem hx,add_zero]
      exact (min_le_left _ _).trans (le_of_not_gt hx)
    · rw [integral_add' (integrable_const _) hi',integral_indicator hE,setIntegral_const,smul_eq_mul]
      have e0 : (∫ _ : Field, ε/2 ∂μ) = ε/2 := by simp
      rw [e0,mul_one]
      exact (add_le_add le_rfl hn).trans_eq (add_halves ε)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp ze] with X hx
  change min |Y X - Z X| 1 = 0 at hx
  by_contra hne
  exact (lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) one_pos).ne' hx

/-- The same field version and the same smoothing sequences work after
tilting. The discrete absolute continuity estimate is uniform in n. -/
theorem tilt (hy : Realizes (FieldTilt.zero p) s D Q b Y) : Realizes p s D T b Y := by
  refine ⟨hy.measurable,?_⟩
  intro U hu W ho hw
  obtain ⟨u,hs,hl,hd⟩ := hy.tests U hu W ho hw
  refine ⟨u,hs,measure_of_ac h.ac (fun _ => measurable_pi_apply _) hl,?_⟩
  intro a ha ε he
  obtain ⟨δ,hδ,hac⟩ := FieldTilt.uniform_ac h.bump h.zero he
  filter_upwards [hd a ha δ hδ] with r hr
  filter_upwards [hr,hac] with n hn h'
  exact h' _ hn

theorem at_zero : TraceSetup (FieldTilt.zero p) s D K Q Q := by
  obtain ⟨C,hC,hp⟩ := h.pair
  refine ⟨h.heat,h.compact,h.inside,h.room,h.small,h.dom,h.spin,h.bump,h.zero,h.zero,C,hC,?_⟩
  filter_upwards [hp] with n hn
  exact ⟨hn.nn,hn.bound,hn.difference⟩

/-- The surface norm bound passes to all bounded area-a.e. continuous
tests with a single constant. -/
theorem norm_estimate :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ b : Space → ℝ, Datum (frontier D.val) b →
      ∀ Y, Realizes (FieldTilt.zero p) s D Q b Y →
        MemLp Y 2 Q.toMeasure ∧
        meanSquare Q.toMeasure Y ≤ ENNReal.ofReal (H * areaSquare (frontier D.val) b) := by
  obtain ⟨H,hH,hr⟩ := h.row_estimate
  refine ⟨H,hH,?_⟩
  intro b hb Y hy
  let P := fun n => torusState (FieldTilt.zero p) n s
  let Z := read (frontier_compact D.property) s b
  have hm (n) : Measurable (Z n) := read_measurable _ _ _ _
  have hw : Tendsto (fun n => (P n).map (Z n)) atTop (𝓝 (Q.map Y)) := by
    refine (hy.weak h.zero).congr' (Eventually.of_forall fun n => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change ((periodic (FieldTilt.zero p) n s).map (layerSmear D s b n)).toMeasure =
      ((torusState (FieldTilt.zero p) n s).map (Z n)).toMeasure
    rw [torusState,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map (hm n) (measurable_torusField _ _)]
    simp only [Z,Function.comp_def,read_torus,layerSmear]
  have aux (R : State) (X : Field → ℝ) (hx : Measurable X) :
      meanSquare (R.map X).toMeasure id = meanSquare R.toMeasure X := by
    rw [ProbabilityMeasure.toMeasure_map,meanSquare,lintegral_map (by fun_prop) hx]
    rfl
  have hbnd : meanSquare Q.toMeasure Y ≤
      ENNReal.ofReal (H * areaSquare (frontier D.val) b) := by
    rw [← aux Q Y hy.measurable]
    refine second_moment_limit hw ((square_limit D.property h.chart_room hb).const_mul H) ?_
    filter_upwards [hr] with n hn
    rw [aux _ _ (hm n)]
    exact hn b
  refine ⟨?_,hbnd⟩
  rw [← eLpNorm_sq hy.measurable.aestronglyMeasurable] at hbnd
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  by_contra hn
  rw [not_lt,top_le_iff] at hn
  rw [hn,ENNReal.top_pow two_ne_zero,top_le_iff] at hbnd
  exact ENNReal.ofReal_ne_top hbnd

/-- For any prescribed dense family there is a common trace and a Borel
reader for each surface datum. The same reader works at zero and nonzero
field, and specializes to the original smooth trace coordinates. -/
theorem bounded_trace (dense : DenseOnSurface (frontier D.val) f) :
    ∃ (γ : TraceMap) (ψ : (Space → ℝ) → Trace → ℝ) (H : ℝ), 0 ≤ H ∧
      SharpTrace D.val (insert Q {T}) γ ∧ Carries D.val (insert Q {T}) f γ ∧
      (∀ b, Datum (frontier D.val) b → Measurable (ψ b) ∧
        Realizes (FieldTilt.zero p) s D Q b (ψ b ∘ γ) ∧
        Realizes p s D T b (ψ b ∘ γ) ∧ MemLp (ψ b ∘ γ) 2 Q.toMeasure ∧
        meanSquare Q.toMeasure (ψ b ∘ γ) ≤ ENNReal.ofReal (H * areaSquare (frontier D.val) b)) ∧
      ∀ i, (ψ (f i) ∘ γ =ᵐ[Q.toMeasure] fun X => γ X i) ∧
        (ψ (f i) ∘ γ =ᵐ[T.toMeasure] fun X => γ X i) := by
  obtain ⟨γ,hγ,hc,_⟩ := h.common dense
  obtain ⟨ψ,hψ⟩ := h.at_zero.extend (mem_insert Q {T}) hγ.1 hc dense
  obtain ⟨H,hH,hn⟩ := h.norm_estimate
  refine ⟨γ,ψ,H,hH,hγ,hc,fun b hb => ?_,fun i => ?_⟩
  · obtain ⟨hm,hr⟩ := hψ b hb
    exact ⟨hm,hr,h.tilt hr,hn b hb _ hr⟩
  · have hi := Datum.test (frontier D.val) (f i)
    have he := h.at_zero.unique hi hi EventuallyEq.rfl (hψ _ hi).2
      (h.at_zero.smooth_realizes (mem_insert Q {T}) hγ.1 hc i)
    exact ⟨he,h.ac.ae_le he⟩

end TraceSetup
end QuarticField.GridSurface
end
