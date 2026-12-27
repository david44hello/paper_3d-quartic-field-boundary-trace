-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TestedApprox

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace SoftOrder
open ExteriorTests PinOrder

abbrev Spins (n R : ℕ) := ↥(cube n R) → ℝ

def spins (p : Parameters) (b : Bool) (n R : ℕ) : ProbabilityMeasure (Spins n R) :=
  cutPinned p n (cube n R) (fixedPins n R b)

def pull (n R : ℕ) (H : Field → ℝ) : Spins n R → ℝ := H ∘ boxField n (cube n R)

theorem pull_int (p : Parameters) (b : Bool) (n R : ℕ) (H : Field → ℝ) (hh : Measurable H) :
    (∫ x, pull n R H x ∂(spins p b n R).toMeasure) = expectation (boxes p n R b) H := by
  rw [expectation, boxes, cutField, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable hh.aestronglyMeasurable]
  rfl

variable {p : Parameters} {K : Specification} {P : State} {b : Bool} {F : Field → ℝ}
  {D : Set Space} {γ : TraceMap} {R : ℕ} {δ : ℝ}

set_option maxHeartbeats 800000

/-- What a single fixed-resolution prediction must achieve in the
lattice approximation. The sequence and the resolution can depend on
the target accuracy and the chosen radius. All inequalities use the
signed observable, so the two boundary signs share the proof.
The fields include the local estimates used in Section 9. -/
structure Witness (p : Parameters) (P : State) (b : Bool) (D : Set Space) (γ : TraceMap)
    (F : Field → ℝ) (R : ℕ) (δ : ℝ) where
  n : ℕ → ℕ
  r : ℕ → ℕ
  mesh_limit : Tendsto n atTop atTop
  radii : Tendsto r atTop atTop
  bulk : LocalWeak (fun i => boxes p (n i) (r i) b) P
  f : ∀ i, Spins (n i) (r i) → ℝ
  g : ∀ i, Spins (n i) (r i) → ℝ
  G : Field → ℝ
  measurable : Measurable[traceSigma γ] G
  integrable : Integrable G P.toMeasure
  tested : ∀ H, Test01 (exterior D) H →
    Tendsto (fun i => ∫ x, g i x * pull (n i) (r i) H x ∂(spins p b (n i) (r i)).toMeasure)
      atTop (𝓝 (∫ X, G X * H X ∂P.toMeasure))
  mse : ∀ᶠ i in atTop, let μ := (spins p b (n i) (r i)).toMeasure
    Integrable (f i) μ ∧ Integrable (g i) μ ∧
    Integrable (fun x => (f i x - g i x)^2) μ ∧ (∫ x, (f i x - g i x)^2 ∂μ) ≤ δ^2
  upper : ∀ H, Test01 (exterior D) H → ∀ᶠ i in atTop,
    let μ := (spins p b (n i) (r i)).toMeasure
    (∫ x, pull (n i) (r i) (signed b F) x * pull (n i) (r i) H x ∂μ) ≤
      (∫ x, f i x * pull (n i) (r i) H x ∂μ) + δ/2
  mean : ∀ᶠ i in atTop, (∫ x, f i x ∂(spins p b (n i) (r i)).toMeasure) ≤
    Mesh.value b (boxes p (n i) R b) F + δ

theorem Witness.bound (z : Witness p P b D γ F R δ) (hd : 0 < δ)
    (hf : IncreasingCylinder F) {H : Field → ℝ} (hh : Test01 (exterior D) H) :
    (∫ X, signed b F X * H X ∂P.toMeasure) ≤ (∫ X, z.G X * H X ∂P.toMeasure) + 2*δ := by
  have hl := z.bulk.2.2 _ (signed_test b hf hh)
  refine pass (Ωj := fun i => Spins (z.n i) (z.r i)) (fun i => (spins p b (z.n i) (z.r i)).toMeasure) z.f z.g
    (fun i => pull (z.n i) (z.r i) H) hd
    (fun _ => hh.basic.1.comp (measurable_boxField _ _)) (fun i x => ?_)
    z.mse (z.tested H hh) ?_
  · have h := hh.basic.2 (boxField (z.n i) _ x)
    exact (abs_of_nonneg h.1).le.trans h.2
  · filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hd))),
      z.upper H hh] with i hi h
    let A := fun X => signed b F X * H X
    have h1 : (∫ X, A X ∂P.toMeasure) - δ/2 <
        (∫ x, pull (z.n i) (z.r i) A x ∂(spins p b (z.n i) (z.r i)).toMeasure) := by
      rw [pull_int p b _ _ A (signed_test b hf hh).1]
      exact hi
    dsimp only [A, pull, Function.comp_apply] at h h1 ⊢
    linarith only [h,h1]

theorem Witness.average (z : Witness p P b D γ F R δ) (hd : 0 < δ)
    (h : ∀ᶠ n in atTop, Mesh.value b (boxes p n R b) F ≤ Mesh.value b P F + δ) :
    expectation P z.G ≤ Mesh.value b P F + 3*δ := by
  have hl := z.tested _ (one (exterior D))
  simp only [pull, Function.comp_apply, mul_one] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [z.mse,z.mean,z.mesh_limit.eventually h] with i hi hm ht
  have herr := tested_error (H := fun _ => 1) hd hi.1 hi.2.1 measurable_const
    (fun _ => (abs_one : |(1:ℝ)| = 1).le) hi.2.2.1 hi.2.2.2
  simp only [mul_one] at herr
  linarith only [ht,hm,(abs_le.mp herr).1]

/-- The transfer to the continuum uses one trace predictor per accuracy.
No single subsequence working simultaneously for all radii is needed. -/
theorem transfer (spin : Inputs.SpinInequalities) (tight : Mesh.Clusters p K)
    (approx : Mesh.InteriorApprox p K) (hp : Mesh.EndLaw p K b P) (hf : IncreasingCylinder F)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop, Nonempty (Witness p P b D γ F R δ)) :
    Approximated P D γ (signed b F) := by
  intro ε he
  have hd := div_pos he (by norm_num : (0:ℝ) < 3)
  obtain ⟨R,⟨z⟩,hr⟩ := ((h _ hd).and (Mesh.cut_iterated spin tight approx hp hf hd)).exists
  have hm := z.average hd (by
    filter_upwards [hr] with n hn
    cases b <;> simp only [Mesh.value, Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [(abs_le.mp hn).1, (abs_le.mp hn).2])
  refine ⟨z.G,z.integrable,z.measurable,fun H hh => (z.bound hd hf hh).trans
    (add_le_add le_rfl (by linarith)),?_⟩
  rw [signed_expectation]
  linarith only [hm]

end SoftOrder

end QuarticField
end
