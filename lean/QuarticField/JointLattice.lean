-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TiltErrors
public import QuarticField.RecoverSpin
public import QuarticField.JointTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open SharpEnergy FieldTilt
variable {s k : ℕ} {p : Parameters} {K : Set Space}

def Smooths (data : Sampling s K) (a : ∀ n, Torus n s → ℝ) (f : ℕ → Test) : Prop :=
  (∀ᶠ r in atTop, f r ∈ regionTests K) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∃ v : Weight Space, Smoothing atTop atTop K data.sites mesh A
    (fun n => atoms (data.z n) (a n)) v
    (fun r n => atoms (data.z n) (data.weights (f r) n)) (fun r => testWeight (f r))

theorem prediction {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {a : ∀ n, Torus n s → ℝ} {f : ℕ → Test}
    (h : Smooths data a f) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (periodic (FieldTilt.zero p) n s).toMeasure
        {φ | d ≤ |smear (a n) φ - torusField n s φ (f r)|} ≤ ENNReal.ofReal ε := by
  obtain ⟨hf,A,hA,v,hg⟩ := h
  obtain ⟨B,hB,hb⟩ := trace_energy dom spin bump s
  have field : ∀ᶠ n in atTop, ∀ α : Torus n s → ℝ,
      meanSquare (periodic (FieldTilt.zero p) n s).toMeasure (smear α) ≤
        ENNReal.ofReal (B * ∑ i, ∑ j, α i * data.G n (data.z n i,data.z n j) * α j) := by
    filter_upwards [hb,data.agrees] with n hn ha
    simp only [ha]
    exact hn
  have ht := lattice_prediction (I := fun n => Torus n s) (z := data.z)
    (Ω := fun n => Torus n s → ℝ) (P := fun n => (periodic (FieldTilt.zero p) n s).toMeasure)
    (φ := fun _ i x => x i) (fun _ i => measurable_pi_apply i) hk hA hB.le data.positive
    data.kernel field hg
  filter_upwards [ht.2 d hd ε he,hf] with r hr hu
  filter_upwards [hr,data.evaluates (f r) hu] with n hn ha
  simp_rw [ha]
  exact hn

theorem tilted_probability {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {Q : State} (hq : Reference (FieldTilt.zero p) s Q)
    {a : ∀ n, Torus n s → ℝ} {f : ℕ → Test}
    (h : Smooths data a f) (Z : ℕ → Field → ℝ) (hm : ∀ n, Measurable (Z n))
    (hz : ∀ n φ, Z n (torusField n s φ) = smear (a n) φ)
    (d : ℝ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real {X | d < |Z n X - X (f r)|} ≤ ε := by
  obtain ⟨δ,hδ,hac⟩ := uniform_ac bump hq he
  filter_upwards [prediction hk dom spin bump h hd hδ] with r hr
  filter_upwards [hr,hac] with n hn hu
  apply hu
  have hset : MeasurableSet {X : Field | d < |Z n X - X (f r)|} :=
    measurableSet_lt measurable_const ((hm n).sub (measurable_pi_apply (f r))).abs
  rw [measureReal_def,torusState,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_torusField _ _) hset]
  refine ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono ?_).trans hn)
  intro φ hh
  change d < |Z n (torusField n s φ) - torusField n s φ (f r)| at hh
  rw [hz] at hh
  exact hh.le

/-- The field and a finite list of lattice smears at the nonzero
field. The free-kernel and sampling estimates are in the hypotheses
Sampling and Smooths. The limiting vector is specified by convergence
of the smooth tests in measure. -/
theorem joint_tilt {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {Q T : State} (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (a : Fin k → ∀ n, Torus n s → ℝ) (f : Fin k → ℕ → Test)
    (h : ∀ i, Smooths data (a i) (f i)) (Y : Field → Fin k → ℝ) (hy : Measurable Y)
    (hl : ∀ i, TendstoInMeasure T.toMeasure (fun r X => X (f i r)) atTop (fun X => Y X i))
    {F : Field → ℝ} (hf : ContinuousObservable F) {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun n => ∫ φ, F (torusField n s φ) * g (fun i => smear (a i n) φ)
      ∂(periodic p n s).toMeasure) atTop (𝓝 (∫ X, F X * g (Y X) ∂T.toMeasure)) := by
  choose R hm hr using fun n => RecoverSpin.recover n s
  let Z := fun n X i => smear (a i n) (R n X)
  have hz (n) (i) : Measurable (fun X => Z n X i) := by
    exact (show Measurable (smear (a i n)) by unfold smear; fun_prop).comp (hm n)
  have hmz (n) : Measurable (Z n) := Measurable.of_eval (hz n)
  have ha : JointTrace.Approximated (fun n => torusState p n s) T Z Y (fun r i => f i r) := by
    refine ⟨fun n => (hmz n).aemeasurable,hy.aemeasurable,?_,hl⟩
    intro i
    exact tilted_probability hk dom spin bump hq (h i) _ (fun n => hz n i)
      (fun n φ => by unfold Z; rw [hr])
  refine (JointTrace.product ht.2 ha hf hg hM).congr' (Eventually.of_forall fun n => ?_)
  have hv : Measurable (fun X => F X * g (Z n X)) := hf.1.mul (hg.measurable.comp (hmz n))
  rw [torusState,ProbabilityMeasure.toMeasure_map,integral_map
    (measurable_torusField _ _).aemeasurable hv.aestronglyMeasurable]
  simp only [Z,hr]

end Infrared

end QuarticField
end
