-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ChartObservation
public import QuarticField.MixIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Recenter
open Buffered Comparison
variable {U K W : Set Space} {n s : ℕ} {B D : Finset Site} {d : Site} {p : Parameters}

theorem box_integral (p : Parameters) (room : Shifted.Room B D d)
    (hB : ∀ x, point n x ∈ U → x-d ∈ B) {F : Inside U → ℝ} (hf : Measurable F)
    (η : Pins D) :
    (∫ φ, F (observe U (boxField n D φ)) ∂(pinned p n D η).toMeasure) =
      ∫ φ, F (read n B d U φ)
        ∂((pinned p n D η).map (Shifted.chart room p n η).read).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map]
  have he := integral_map (μ := (pinned p n D η).toMeasure)
    (Shifted.chart room p n η).measurable.aemeasurable
    (hf.comp (read_meas n B d U)).aestronglyMeasurable
  exact (integral_congr_ae (ae_of_all _ fun φ =>
    congrArg F (box_read (p := p) room η hB φ))).trans he.symm

def E (U : Set Space) (F : Inside U → ℝ) (P : State) :=
  ∫ X, F (observe U X) ∂P.toMeasure

def Within (C ε a b : ℝ) := a ≤ C*b + ε ∧ b ≤ C*a + ε

theorem average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C ε b : ℝ} {f : Ω → ℝ} (hi : Integrable f μ)
    (h : ∀ᵐ x ∂μ, Within C ε (f x) b) : Within C ε (∫ x, f x ∂μ) b := by
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const (C*b+ε)) (h.mono fun _ h => h.1)
  · have hu := integral_mono_ae (integrable_const b) ((hi.const_mul C).add (integrable_const ε))
      (h.mono fun _ h => h.2)
    simp only [Pi.add_apply,integral_add (hi.const_mul _) (integrable_const _),
      integral_const,probReal_univ,one_smul,integral_const_mul] at hu
    exact hu

theorem compare {C ε : ℝ} (fit : TorusChart.Fits n s B) (room : Shifted.Room B D d)
    (hB : ∀ x, point n x ∈ U → x-d ∈ B)
    (hk : ∀ x, point n x ∈ U → point n (x-d) ∈ K) (hu : |p.field| ≤ (mesh n^2)⁻¹)
    (hc : ∀ P Q : BlockLaw B, Mixed p n B P → Mixed p n B Q →
      ∀ G, LocalTest n B K G →
        (∫ φ, G φ ∂P.toMeasure) ≤ C * (∫ φ, G φ ∂Q.toMeasure) + ε)
    {P : State} (hp : Mixture p n D P)
    {F : Inside U → ℝ} (hf : Measurable F) (hb : ∀ y, F y ∈ Icc 0 1) :
    Within C ε (E U F P) (E U F (torusState p n s)) := by
  obtain ⟨ν,ha,hi,he⟩ := MixIntegral.average hp (hf.comp (measurable_observe U)) (fun _ => hb _)
  unfold E
  simp only [Function.comp_apply] at he hi
  rw [he]
  refine average hi ?_
  filter_upwards [ha] with η hη
  rw [box_integral p room hB hf, torus_integral p fit hB hf]
  have hx := (Buffered.box room hη hu).mixed
  have hy := (Buffered.torus fit hu).mixed
  have ht : LocalTest n B K (F ∘ read n B d U) := test hf hb hk
  exact ⟨hc _ _ hx hy _ ht,hc _ _ hy hx _ ht⟩

theorem paired (spin : Inputs.SpinInequalities) (h : FixedDistance p) (hs : Encloses U s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ) (D : ℕ → Finset Site) (P : ℕ → State),
      Exhausts a D → (∀ j, Mixture p (a j) (D j) (P j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ F : Inside U → ℝ,
        Measurable F → (∀ y, F y ∈ Icc 0 1) →
        Within C ε (E U F (P j)) (E U F (torusState p (a j) s)) := by
  obtain ⟨z,r,K,hk,hsub,hchart⟩ := chart hs
  obtain ⟨C,hC,hc⟩ := local_comparison p spin h hk Metric.isOpen_ball Metric.isBounded_ball hsub
  refine ⟨C,hC,?_⟩
  intro a D P ha hp ε he
  filter_upwards [ha.1.eventually (hc ε he), ha.1.eventually hchart,ha.2.2 (r+‖z‖+2),
    ha.1.eventually (Cut.small_field p.field),ha.1.eventually
      (Cut.mesh_small.eventually (gt_mem_nhds zero_lt_one))] with j hj hg hd hfield hm
  obtain ⟨B,hB⟩ := sites (a j) (Metric.isBounded_ball (x := (0:Space)) (r := r))
  have ht := fits hg.1 hB
  have hr := room hB hd hm.le
  have hb (x) (hx : point (a j) x ∈ U) : x - offset (a j) z ∈ B :=
    (hB _).mpr (hsub (subset_closure (hg.2 x hx)))
  exact fun _ hf hbound => compare ht hr hb hg.2 hfield (hj B hB) (hp j) hf hbound

end Recenter

end QuarticField
end
