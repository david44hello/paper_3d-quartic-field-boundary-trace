-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SampleGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

variable {d s : ℕ} {p : Parameters} {K W D : Set Space} {Q T : State}
  {G : (Fin d → ℝ) → ℝ} {Y : Field → Fin d → ℝ} {V : Field → ℝ}

private theorem unit_diff {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |x - y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

/-- Joint convergence tests the absolute error against a fixed bulk
observable. Continuity of G on each compact ball suffices. -/
theorem JointTrace.abs_error {P : ℕ → State} (hp : LocalWeak P T)
    {Z : ℕ → Field → Fin d → ℝ} {u : ℕ → Fin d → Test}
    (ha : JointTrace.Approximated P T Z Y u)
    (hv : ContinuousObservable V) (hv1 : ∀ X, V X ∈ Icc 0 1)
    (hg : Continuous G) (hg1 : ∀ z, G z ∈ Icc 0 1) :
    Tendsto (fun n => ∫ X, |V X - G (Z n X)| ∂(P n).toMeasure) atTop
      (𝓝 (∫ X, |V X - G (Y X)| ∂T.toMeasure)) := by
  refine JointTrace.joint (H := fun X z => |V X - G z|) hp ha
    ⟨?_, ⟨1, fun X z => ?_⟩, ?_⟩ ?_
  · exact ((hv.1.comp measurable_fst).sub (hg.measurable.comp measurable_snd)).abs
  · rw [abs_abs]
    exact unit_diff (hv1 X) (hg1 z)
  · intro X X' z w hx hx' hl hz
    exact ((hv.2.2 X X' hx hx' hl).sub ((hg.tendsto w).comp hz)).abs
  · intro R ε hε
    have hu := (isCompact_closedBall (0 : Fin d → ℝ) R).uniformContinuousOn_of_continuous
      hg.continuousOn
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp hu ε hε
    refine ⟨δ,hδ,fun X z w hz hw hd => ?_⟩
    have h1 := h z (mem_closedBall_zero_iff.mpr hz) w (mem_closedBall_zero_iff.mpr hw) hd
    rw [Real.dist_eq] at h1
    rw [← Real.norm_eq_abs (V X - G z), ← Real.norm_eq_abs (V X - G w)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, Real.norm_eq_abs, abs_sub_comm]
    exact h1

namespace Infrared
open SharpEnergy

/-- Convergence of the mean absolute error under the actual periodic spin law. -/
theorem joint_tilt_abs {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (a : Fin d → ∀ n, Torus n s → ℝ) (u : Fin d → ℕ → Test)
    (h : ∀ i, Smooths data (a i) (u i)) (hy : Measurable Y)
    (hl : ∀ i, TendstoInMeasure T.toMeasure (fun r X => X (u i r)) atTop (fun X => Y X i))
    (hv : ContinuousObservable V) (hv1 : ∀ X, V X ∈ Icc 0 1)
    (hg : Continuous G) (hg1 : ∀ z, G z ∈ Icc 0 1) :
    Tendsto (fun n => ∫ φ, |V (torusField n s φ) - G (fun i => smear (a i n) φ)|
      ∂(periodic p n s).toMeasure) atTop (𝓝 (∫ X, |V X - G (Y X)| ∂T.toMeasure)) := by
  choose R hm hr using fun n => RecoverSpin.recover n s
  let Z := fun n X i => smear (a i n) (R n X)
  have hz (n) (i) : Measurable (fun X => Z n X i) := by
    exact (show Measurable (smear (a i n)) by unfold smear; fun_prop).comp (hm n)
  have hmz (n) : Measurable (Z n) := Measurable.of_eval (hz n)
  have ha : JointTrace.Approximated (fun n => torusState p n s) T Z Y (fun r i => u i r) := by
    refine ⟨fun n => (hmz n).aemeasurable,hy.aemeasurable,?_,hl⟩
    intro i
    exact tilted_probability hk dom spin bump hq (h i) _ (fun n => hz n i)
      (fun n φ => by unfold Z; rw [hr])
  refine (JointTrace.abs_error ht.2 ha hv hv1 hg hg1).congr' (Eventually.of_forall fun n => ?_)
  have hm' : Measurable (fun X => |V X - G (Z n X)|) :=
    (hv.1.sub (hg.measurable.comp (hmz n))).abs
  rw [torusState, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_torusField _ _).aemeasurable hm'.aestronglyMeasurable]
  simp only [Z, hr]

/-- Each coordinate can use its own subsequence. The tuple then converges
almost surely and one tuple of tests inside W suffices for the given error. -/
theorem local_tuple (u : Fin d → ℕ → Test)
    (hw : ∀ i, ∀ᶠ r in atTop, u i r ∈ regionTests W) (hy : Measurable Y)
    (hl : ∀ i, TendstoInMeasure T.toMeasure (fun r X => X (u i r)) atTop (fun X => Y X i))
    (hg : Continuous G) (hg1 : ∀ z, G z ∈ Icc 0 1) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Fin d → Test, (∀ i, t i ∈ regionTests W) ∧
      (∫ X, |G (fun i => X (t i)) - G (Y X)| ∂T.toMeasure) < ε := by
  choose b hb hb' using fun i => (hl i).exists_seq_tendsto_ae
  let t := fun r i => u i (b i r)
  let Z := fun r (X : Field) i => X (t r i)
  have hm (r) : Measurable (Z r) := Measurable.of_eval fun i => measurable_pi_apply (t r i)
  have hs : ∀ᶠ r in atTop, ∀ i, t r i ∈ regionTests W :=
    eventually_all.mpr fun i => (hb i).tendsto_atTop.eventually (hw i)
  have hc : ∀ᵐ X ∂T.toMeasure, Tendsto (fun r => |G (Z r X) - G (Y X)|) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hb'] with X hx
    have hz : Tendsto (fun r => Z r X) atTop (𝓝 (Y X)) :=
      tendsto_pi_nhds.mpr fun i => hx i
    simpa only [Function.comp_apply, sub_self, abs_zero] using
      (((hg.tendsto _).comp hz).sub (tendsto_const_nhds (x := G (Y X)))).abs
  have ht : Tendsto (fun r => ∫ X, |G (Z r X) - G (Y X)| ∂T.toMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := T.toMeasure)
      (F := fun r X => |G (Z r X) - G (Y X)|) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun r => ((hg.measurable.comp (hm r)).sub (hg.measurable.comp hy)).abs.aestronglyMeasurable)
      (integrable_const 1)
      (fun r => ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_abs]
        exact unit_diff (hg1 _) (hg1 _)) hc
    simpa only [integral_zero] using h
  obtain ⟨r,hr,hr'⟩ := (hs.and (ht.eventually_lt_const he)).exists
  exact ⟨t r, hr, hr'⟩

/-- A single local observable works in the limit and at every sufficiently
fine mesh. The strict continuum estimate leaves room for the mesh limit. -/
theorem smooth_tuple {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (a : Fin d → ∀ n, Torus n s → ℝ) (u : Fin d → ℕ → Test)
    (h : ∀ i, Smooths data (a i) (u i))
    (hw : ∀ i, ∀ᶠ r in atTop, u i r ∈ regionTests W) (hy : Measurable Y)
    (hl : ∀ i, TendstoInMeasure T.toMeasure (fun r X => X (u i r)) atTop (fun X => Y X i))
    (hg : Continuous G) (hg1 : ∀ z, G z ∈ Icc 0 1) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Field → ℝ, ContinuousObservable V ∧ (∀ X, V X ∈ Icc 0 1) ∧
      Measurable[regionSigma W] V ∧
      (∫ X, |V X - G (Y X)| ∂T.toMeasure) ≤ ε ∧
      ∀ᶠ n in atTop, (∫ φ, |V (torusField n s φ) - G (fun i => smear (a i n) φ)|
        ∂(periodic p n s).toMeasure) ≤ ε := by
  obtain ⟨t,hs,herr⟩ := local_tuple u hw hy hl hg hg1 he
  let F := fun X : Field => G (fun i => X (t i))
  have hF (X) : F X ∈ Icc 0 1 := hg1 _
  have obs : ContinuousObservable F := by
    refine ⟨hg.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (t i)),
      ⟨1,fun X => ?_⟩, ?_⟩
    · rw [abs_of_nonneg (hF X).1]
      exact (hF X).2
    · intro X X' hx hx' hconv
      exact (hg.tendsto _).comp (tendsto_pi_nhds.mpr fun i => hconv.test hx hx' (t i))
  have loc : Measurable[regionSigma W] F := by
    have ho : Measurable[regionSigma W] (observe W) := Measurable.of_comap_le le_rfl
    have hm : Measurable (fun x : Inside W => fun i => x ⟨t i,hs i⟩) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (hg.measurable.comp hm).comp ho
  have lim := joint_tilt_abs hk dom spin bump hq ht a u h hy hl obs hF hg hg1
  exact ⟨F,obs,hF,loc,herr.le,(lim.eventually_lt_const herr).mono fun _ hn => hn.le⟩

end Infrared

open Infrared SharpEnergy
variable {family : Set State} {γ : TraceMap} {f : ℕ → Test}

/-- With explicit coordinate witnesses only the selected indices need
layer estimates. The constants may vary with the coordinate. -/
theorem CommonTrace.Carries.smooth_coordinates (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (a : ℕ → ∀ n, Torus n s → ℝ) (j : Fin d → ℕ)
    (room : ∀ i, tsupport (f (j i)) ∩ frontier D ⊆ interior K)
    (layer : ∀ i, ∃ B : ℝ, ∀ᶠ n in atTop,
      Controlled (atoms (position n s) (a (j i) n)) (grid s K n) B (mesh n))
    (weak : ∀ i, ∀ ψ : C(Space, ℝ),
      Tendsto (fun n => (atoms (position n s) (a (j i) n)).eval ψ)
        atTop (𝓝 (∫ y, ψ y * f (j i) y ∂surfaceMeasure (frontier D))))
    (hg : Continuous G) (hg1 : ∀ z, G z ∈ Icc 0 1)
    (ho : IsOpen W) (hw : frontier D ⊆ W) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Field → ℝ, ContinuousObservable V ∧ (∀ X, V X ∈ Icc 0 1) ∧
      Measurable[regionSigma W] V ∧
      (∫ X, |V X - G (fun i => γ X (j i))| ∂T.toMeasure) ≤ ε ∧
      ∀ᶠ n in atTop, (∫ φ, |V (torusField n s φ) - G (fun i => smear (a (j i) n) φ)|
        ∂(periodic p n s).toMeasure) ≤ ε := by
  choose B hb using layer
  choose u hu hsm using fun i =>
    smooths_both_sides heat hk hs small hD (room i) (hb i) (weak i) D (Or.inl rfl)
  have hy : Measurable (fun X i => γ X (j i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ
  exact smooth_tuple hk dom spin bump hq ht (fun i => a (j i)) u hsm
    (fun i => (hu i).2.1 W ho (inter_subset_right.trans hw)) hy
    (fun i => carry (j i) D (Or.inl rfl) (u i) (hu i) T hT) hg hg1 he

/-- Fix the dense family supplied by the sharp trace before choosing any
lattice weights. The same family works for all finite lists, functions,
neighborhoods and error tolerances. -/
theorem SharpTrace.smooth_coordinates (h : SharpTrace D family γ) (hD : BoundedDomain D)
    (hT : T ∈ family) (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) :
    ∃ f : ℕ → Test, DenseOnSurface (frontier D) f ∧ CommonTrace.Carries D family f γ ∧
      ∀ a : ℕ → ∀ n, Torus n s → ℝ,
      (∀ i, tsupport (f i) ∩ frontier D ⊆ interior K) →
      (∀ i, ∃ B : ℝ, ∀ᶠ n in atTop,
        Controlled (atoms (position n s) (a i n)) (grid s K n) B (mesh n)) →
      (∀ i, ∀ ψ : C(Space, ℝ), Tendsto (fun n => (atoms (position n s) (a i n)).eval ψ)
        atTop (𝓝 (∫ y, ψ y * f i y ∂surfaceMeasure (frontier D)))) →
      ∀ {d : ℕ} (j : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ), Continuous G →
      (∀ z, G z ∈ Icc 0 1) → ∀ W : Set Space, IsOpen W → frontier D ⊆ W →
      ∀ ε : ℝ, 0 < ε →
      ∃ V : Field → ℝ, ContinuousObservable V ∧ (∀ X, V X ∈ Icc 0 1) ∧
        Measurable[regionSigma W] V ∧
        (∫ X, |V X - G (fun i => γ X (j i))| ∂T.toMeasure) ≤ ε ∧
        ∀ᶠ n in atTop, (∫ φ, |V (torusField n s φ) - G (fun i => smear (a (j i) n) φ)|
          ∂(periodic p n s).toMeasure) ≤ ε := by
  obtain ⟨f,hd,hf⟩ := h.2.2
  have carry : CommonTrace.Carries D family f γ := fun i U hu => (hf i U hu).2
  refine ⟨f,hd,carry,?_⟩
  intro a room layer weak d j G hg hg1 W ho hw ε he
  exact carry.smooth_coordinates h.1 hD hT heat hk hs small dom spin bump hq ht a j
    (fun i => room (j i)) (fun i => layer (j i)) (fun i => weak (j i)) hg hg1 ho hw he

end QuarticField
end
