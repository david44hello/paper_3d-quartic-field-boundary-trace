-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CollarSplit
public import QuarticField.FrontierNull
public import QuarticField.ReferenceTheorem
public import QuarticField.CommonTrace
public import QuarticField.SharpEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Collar
open scoped ENNReal
open SharpEnergy
variable {p : Parameters} {D : Domain} {Q T : State} {s : ℕ} {f : Test}

theorem ae_small {r : ℕ → Test}
    (hi : ∀ n, Integrable (fun X => X (r n) ^ 2) Q.toMeasure)
    (ht : Tendsto (fun n => ∫ X, X (r n) ^ 2 ∂Q.toMeasure) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, ∀ᵐ X ∂Q.toMeasure, Tendsto (fun n => X (r (σ n))) atTop (𝓝 0) := by
  have he (n) : meanSquare Q.toMeasure (fun X => X (r n)) =
      ENNReal.ofReal (∫ X, X (r n)^2 ∂Q.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun X => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hm : Tendsto (fun n => meanSquare Q.toMeasure (fun X => X (r n))) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hp := eLpNorm_zero_of_meanSquare
    (Eventually.of_forall fun n => (measurable_pi_apply (r n)).aestronglyMeasurable) hm
  have hv : TendstoInMeasure Q.toMeasure (fun n X => X (r n)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    change Tendsto (fun n => eLpNorm ((fun X : Field => X (r n)) - (0 : Field → ℝ))
      2 Q.toMeasure) atTop (𝓝 0)
    simp only [sub_zero]
    exact hp
  obtain ⟨σ,_,ha⟩ := hv.exists_seq_tendsto_ae
  exact ⟨σ,ha⟩

def Recover (D : Domain) (p : Parameters) (f : Test) :=
  ∃ g : Inside D.val × Inside (exterior D.val) → ℝ, Measurable g ∧
    ∀ P, BoxLimit p P → (fun X => g (observe D.val X,observe (exterior D.val) X)) =ᵐ[P.toMeasure]
      (fun X => X f)

/-- The subsequence is selected on one zero-field reference. It then
works for all the box limits, separately almost surely under each law. -/
theorem recover (density : UniformDensities p)
    {U : Set Space} (ho : IsOpen U) (hb : Bornology.IsBounded U) (hs : Encloses U s)
    (ht : Reference p s T) (hac : T.toMeasure ≪ Q.toMeasure) (hq : FieldLaw Q)
    (hf : f ∈ regionTests U)
    {C : ℝ} (hrow : ∀ r ∈ regionTests U, Integrable (fun X => X r ^ 2) Q.toMeasure ∧
      (∫ X, X r ^ 2 ∂Q.toMeasure) ≤ C * (∫ x, (r x)^2)) (D : Domain) :
    Recover D p f := by
  obtain ⟨g,h,hg,hh,hsupp,hzero⟩ := collar_split D f D.frontier_null
  let r := fun n => f - g n - h n
  have hr (n) : r n ∈ regionTests U := (hsupp n).trans hf
  have hu := fun n => hrow (r n) (hr n)
  have hlim : Tendsto (fun n => ∫ X, X (r n)^2 ∂Q.toMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hzero.const_mul C)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hu n).2)
  obtain ⟨σ,ha⟩ := ae_small (fun n => (hu n).1) hlim
  let L := fun n => f - r (σ n)
  have hL (n) : L n ∈ regionTests U :=
    (tsupport_sub _ _).trans (union_subset hf (hr _))
  have he : ∀ᵐ X ∂Q.toMeasure, Tendsto (fun n => X (L n)) atTop
      (𝓝 (limsup (fun _ : ℕ => X f) atTop)) := by
    filter_upwards [ha,ae_all_iff.mpr (fun n => field_sub hq f (r (σ n)))] with X hX hY
    simp only [L,hY,limsup_const]
    simpa using (tendsto_const_nhds (x := X f)).sub hX
  let a (n) : ↥(regionTests D.val) := ⟨g (σ n),hg _⟩
  let b (n) : ↥(regionTests (exterior D.val)) := ⟨h (σ n),hh _⟩
  refine ⟨fun Y => limsup (fun n => Y.1 (a n) + Y.2 (b n)) atTop,
    Measurable.limsup (fun n => ((measurable_pi_apply (a n)).comp measurable_fst).add
      ((measurable_pi_apply (b n)).comp measurable_snd)),?_⟩
  intro P hp
  obtain ⟨M,_,hm⟩ := density U ho hb s T hs ht
  have hPQ : marginal P U ≪ marginal Q U :=
    ((Measure.absolutelyContinuous_of_le (hm P hp).1).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left M)).trans (hac.map (measurable_observe U))
  have he' := CommonTrace.ae_transfer (k := fun _ => f) (l := L)
    (Eventually.of_forall fun _ => hf) (Eventually.of_forall hL) hPQ he
  filter_upwards [he',ae_all_iff.mpr (fun n => field_sub hp.fieldLaw f (r (σ n))),
    ae_all_iff.mpr (fun n => field_sub hp.fieldLaw (f - g (σ n)) (h (σ n))),
    ae_all_iff.mpr (fun n => field_sub hp.fieldLaw f (g (σ n)))] with X hx h1 h2 h3
  simp only [limsup_const] at hx
  apply Tendsto.limsup_eq
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  change X (f - r (σ n)) = X (g (σ n)) + X (h (σ n))
  rw [h1]
  unfold r
  rw [h2,h3]
  ring

end Collar

end QuarticField
end
