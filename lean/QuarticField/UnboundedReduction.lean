-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BoundedPrediction
public import QuarticField.PatchWitness

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open Prediction CommonTrace SoftOrder PinOrder ExteriorTests
variable {p : Parameters} {D W : Set Space} {E : Domain} {s d : ℕ} {Q P : State}
  {f : ℕ → Test} {γ : TraceMap} {a r : ℕ → ℕ} {b : Bool} {j : Fin d → ℕ}
  {F : Field → ℝ} {R : ℕ} {v : ℕ → Field → ℝ} {δ : ℝ} {S : Specification}

/-- Approximate a fixed sequence of local functions on a single torus
using only tests on the common patch. The subsequence can be chosen
after fixing the tolerance. -/
def PatchApprox (p : Parameters) (D : Set Space) (E : Domain) (s : ℕ)
    (f : ℕ → Test) (v : ℕ → Field → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
    ∃ (τ : ℕ → ℕ) (d : ℕ) (j : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      Tendsto τ atTop atTop ∧ Shared D E f j ∧ Continuous g ∧
      (∀ z, |g z| ≤ 1) ∧ ∀ᶠ i in atTop,
        (∫ X, (v (a (τ i)) X - g (lifted E s f j (a (τ i)) X))^2
          ∂(torusState p (a (τ i)) s).toMeasure) ≤ ε

/-- Only the finite-volume bounds for the selected predictor appear
in the remaining obligation. The endpoint and its trace are built later. -/
def At (p : Parameters) (D : Set Space) (b : Bool) (f : ℕ → Test)
    (F : Field → ℝ) (R : ℕ) : Prop :=
  ∃ (E : Domain) (s : ℕ) (Q : State) (K W : Set Space) (v : ℕ → Field → ℝ),
    IsCompact K ∧ K ⊆ chart s ∧ frontier E.val ⊆ interior K ∧
    (∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2) ∧ Reference (FieldTilt.zero p) s Q ∧
    IsOpen W ∧ frontier E.val ⊆ W ∧ Encloses W s ∧
    (∀ᶠ n in atTop, Measurable[regionSigma W] (v n) ∧ ∀ X, |v n X| ≤ 1) ∧
    OrderedAt p D b F R v ∧ PatchApprox p D E s f v

def FiniteLocalization (p : Parameters) : Prop :=
  ∀ b : Bool, ∀ D : Set Space, Regular D →
    ∃ f : ℕ → Test, (∀ T, DenseOnSurface T f) ∧ ∀ (l : ℕ) (u : Fin l → Test)
      (t : Fin l → ℝ), (∀ i, Orthants.Positive D (u i)) → ∀ k : ℕ,
      ∀ᶠ R in atTop, At p D b f (Ramp.cylinder u t k) R

theorem endpoint_sequence (h : PhaseInputs p) (common : CommonLaws p S)
    (hp : Mesh.EndLaw p S b P) :
    ∃ a r : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto r atTop atTop ∧
      (∀ n, 0 < r n) ∧ LocalWeak (sequence p a r b) P := by
  have tight := (Patch.mixture_compact h.spin h.comparison common.references).box
  obtain ⟨a,ha,hseq⟩ := Mesh.selected h.spin
    (Mesh.interior_approx h.spin h.comparison common tight)
    (tight.clusters h.spin h.comparison common)
  obtain ⟨Q,hQ,_,hq⟩ := hseq b
  have he := hQ.unique hp
  subst Q
  have hr := tendsto_add_atTop_nat 1
  exact ⟨fun n => a (n+1),fun n => n+1,ha.tendsto_atTop.comp hr,hr,
    fun _ => Nat.succ_pos _,hq.subseq hr⟩

theorem to_witness (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hp : LocallyNormal p P) (hd : Regular D) (dense : ∀ T, DenseOnSurface T f)
    (hγ : SharpTrace D {P | LocallyNormal p P} γ)
    (carry : Carries D {P | LocallyNormal p P} f γ)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) (hr' : ∀ n, 0 < r n)
    (bulk : LocalWeak (sequence p a r b) P) (hf : Measurable F)
    (hδ : 0 < δ) (data : At p D b f F R) : Nonempty (Witness p P b D γ F R δ) := by
  obtain ⟨E,s,Q,K,W,v,hk,hK,room,small,hq,ho,hw,he,hv,ord,est⟩ := data
  obtain ⟨ε,hε,htransfer⟩ := loss_transfer h he b hδ
  obtain ⟨τ,d,j,g,hτ,shared,hg,hb,approx⟩ := est ε hε a ha
  have hv' : ∀ᶠ n in atTop, Measurable (v n) ∧ ∀ X, |v n X| ≤ 1 :=
    hv.mono fun _ hn => ⟨hn.1.mono (regionSigma_le W) le_rfl,hn.2⟩
  refine witness h heat hp hd dense hγ carry shared hk hK room small hq ho hw he
    (ha.comp hτ) (hr.comp hτ) (fun i => hr' (τ i)) (bulk.subseq hτ) hg hb hδ hf hv' ?_ ord
  filter_upwards [hτ.eventually (htransfer a r ha hr hr'),approx,
    (ha.comp hτ).eventually hv,(ha.comp hτ).eventually (lifted_local s f j ho hw)]
    with i hi hei hm hloc
  exact hi _ _ hm.1 (hg.measurable.comp hloc) hm.2 (fun _ => hb _) hei

theorem localized (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (common : CommonLaws p S) (est : FiniteLocalization p) : LocalizedTests p S := by
  intro b P hp D hd
  obtain ⟨f,dense,hf⟩ := est b D hd
  obtain ⟨γ,hγ,carry,_⟩ := UnboundedTrace.common h heat hd (dense _)
  obtain ⟨a,r,ha,hr,hr',bulk⟩ := endpoint_sequence h common hp
  refine ⟨γ,sharpTrace_mono (singleton_subset_iff.mpr hp.1.1) hγ,?_⟩
  intro l u t hu k δ hδ
  filter_upwards [hf l u t hu k] with R hR
  exact to_witness h heat hp.1.1 hd dense hγ carry ha hr hr' bulk
    (Test01.ramp hu t k).basic.1 hδ hR

end GridPatch

open Inputs
theorem from_local_predictions (inputs : ∀ p, PhaseInputs p) (ghs : ∀ p, GHS p)
    (hm : ∀ p, InteriorMean p) (heat : Heat.LineEstimate) (src : NetRisk.Estimates)
    (est : ∀ p, GridPatch.FiniteLocalization p) : MainResults :=
  from_localized inputs ghs hm heat src (fun p _ h =>
    GridPatch.localized (inputs p) heat h (est p))

end QuarticField
end
