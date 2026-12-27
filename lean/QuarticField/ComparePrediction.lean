-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ReferenceError
public import QuarticField.ReferenceCompare
public import QuarticField.PeriodicOpen

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
namespace Prediction
open ExteriorTests Recenter
open scoped NNReal

variable {P T : State} {γ : TraceMap} {U W D : Set Space} {F G H : Field → ℝ}
  {p : Parameters} {s t : ℕ} {v : ℕ → Field → ℝ} {a : ℕ → ℕ} {L : ℕ → State}

/-- Uniform comparison of tests on one fixed neighbourhood. The test
in the expectation may depend on the mesh. -/
def ComparisonAt (L R : ℕ → State) (W : Set Space) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : Inside W → ℝ,
    Measurable f → (∀ y, f y ∈ Icc 0 1) → E W f (L n) ≤ C * E W f (R n) + ε

theorem compare_tori (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) (ht : Encloses W t) :
    ∃ C : ℝ, 0 ≤ C ∧ ComparisonAt (fun n => torusState p n t)
      (fun n => torusState p n s) W C := by
  rcases le_total s t with h|h
  · obtain ⟨C,hC,hc⟩ := paired_tori spin fixed hs
    refine ⟨C,hC,fun ε he => ?_⟩
    filter_upwards [hc ε he] with n hn using fun f hf hb => (hn t h f hf hb).1
  · obtain ⟨C,hC,hc⟩ := paired_tori spin fixed ht
    refine ⟨C,hC,fun ε he => ?_⟩
    filter_upwards [hc ε he] with n hn using fun f hf hb => (hn s h f hf hb).2

theorem compare_boxes (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) {B : ℕ → Finset Site} (ha : Exhausts a B)
    (hl : ∀ j, Mixture p (a j) (B j) (L j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ComparisonAt L (fun j => torusState p (a j) s) W C := by
  obtain ⟨C,hC,hc⟩ := Recenter.paired spin fixed hs
  refine ⟨C,hC,fun ε he => ?_⟩
  filter_upwards [hc a B L ha hl ε he] with j hj using fun f hf hb => (hj f hf hb).1

theorem read_error (hf : unit F) (hg : unit G)
    (hF : Measurable[regionSigma W] F) (hG : Measurable[regionSigma W] G) :
    ∃ f : Inside W → ℝ, Measurable f ∧ (∀ y, f y ∈ Icc 0 1) ∧
      ∀ P : State, E W f P = gap P F G := by
  have hm : Measurable[regionSigma W] (fun X => |F X - G X|) := by
    let : MeasurableSpace Field := regionSigma W
    exact (hF.sub hG).abs
  obtain ⟨u,hu,he⟩ := hm.exists_eq_measurable_comp (f := observe W)
  refine ⟨fun y => max 0 (min 1 (u y)),measurable_const.max (measurable_const.min hu),
    fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,fun P => ?_⟩
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have hb : |F X - G X| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hf.2 X
    obtain ⟨h₃,h₄⟩ := hg.2 X
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx : |F X - G X| = u (observe W X) := congrFun he X
  change max 0 (min 1 (u (observe W X))) = _
  rw [← hx,min_eq_right hb,max_eq_right (abs_nonneg _)]

/-- Compare the continuum prediction errors by reading the same trace
from the two restrictions. This uses a single pair of laws at a time. -/
theorem compare_gap {family : Set State} (h : SharpTrace D family γ) (hp : P ∈ family)
    (ht : T ∈ family) (hw : IsOpen W) (hs : frontier D ⊆ W)
    {C : ℝ≥0} (hle : marginal P W ≤ C • marginal T W)
    {g : Trace → ℝ} (hg : Measurable g) (hb : ∀ t, |g t| ≤ 1)
    (hG : Measurable[regionSigma W] G) (hG' : unit G) :
    gap P (g ∘ γ) G ≤ C * gap T (g ∘ γ) G := by
  obtain ⟨φ,hφ,eqP,eqT⟩ := h.read_pair hp ht hw hs
  obtain ⟨u,hu,he⟩ := hG.exists_eq_measurable_comp (f := observe W)
  let f := fun y => |g (φ y) - u y|
  have hf : Measurable f := ((hg.comp hφ).sub hu).abs
  have equiv (Q : State) (eq : φ ∘ observe W =ᵐ[Q.toMeasure] γ) :
      (∫ y, f y ∂marginal Q W) = gap Q (g ∘ γ) G := by
    rw [marginal,integral_map (measurable_observe W).aemeasurable hf.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [eq] with X hx
    change |g ((φ ∘ observe W) X) - (u ∘ observe W) X| = _
    rw [hx,← he]
    rfl
  have hi : Integrable f (marginal T W) := by
    apply (integrable_map_measure hf.aestronglyMeasurable (measurable_observe W).aemeasurable).mpr
    refine Integrable.of_bound (hf.comp (measurable_observe W)).aestronglyMeasurable 2
      (ae_of_all _ fun X => ?_)
    change ‖|g (φ (observe W X)) - (u ∘ observe W) X|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs,← he]
    exact (abs_sub _ _).trans ((add_le_add (hb _) (hG'.norm _)).trans (by norm_num))
  have h' := integral_mono_measure hle (ae_of_all _ fun _ => abs_nonneg _)
    (hi.smul_measure_nnreal (c := C))
  rw [integral_smul_nnreal_measure,equiv P eqP,equiv T eqT] at h'
  exact h'

/-- The finite layer screens the interior test from any fixed smooth
exterior observation at all sufficiently fine meshes. -/
def Screens (L : ℕ → State) (U : Set Space) (F : Field → ℝ) (v : ℕ → Field → ℝ) : Prop :=
  ∀ H, Test01 U H → ∀ᶠ j in atTop, paired (L j) F H = paired (L j) (v j) H

theorem test_product (hf : ContinuousObservable F) (hh : Test01 U H) :
    ContinuousObservable (fun X => F X * H X) := by
  obtain ⟨C,hc⟩ := hf.2.1
  refine ⟨hf.1.mul hh.basic.1,⟨C,fun X => ?_⟩,fun X Y hx hy hl =>
    (hf.2.2 X Y hx hy hl).mul (hh.limit hx hy hl)⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit.norm hh.basic X)).trans (hc X)

theorem limit_error (hl : LocalWeak L P) (hf : ContinuousObservable F)
    (hg : ContinuousObservable G) (hG : unit G) (hv : ∀ᶠ n in atTop, unit (v n))
    (screen : Screens L U F v) {ε : ℝ} (he : ∀ᶠ n in atTop, gap (L n) (v n) G ≤ ε)
    (H : Field → ℝ) (hh : Test01 U H) :
    |paired P F H - paired P G H| ≤ ε := by
  refine le_of_tendsto ((hl.2.2 _ (test_product hf hh)).sub (hl.2.2 _ (test_product hg hh))).abs ?_
  filter_upwards [screen H hh,hv,he] with n hn hu h
  change |paired (L n) F H - paired (L n) G H| ≤ _
  rw [hn]
  exact (paired_gap (hu.int _) (hG.int _) hh.basic).trans h

end Prediction

end QuarticField
end
