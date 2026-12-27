-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.UnboundedTrace
public import QuarticField.CommonGrid
public import QuarticField.CutLocal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open Prediction CommonTrace SoftOrder PinOrder ExteriorTests
variable {p : Parameters} {D W : Set Space} {E : Domain} {s d : ℕ} {Q P : State}
  {f : ℕ → Test} {γ : TraceMap} {a r : ℕ → ℕ} {b : Bool} {j : Fin d → ℕ}

def sequence (p : Parameters) (a r : ℕ → ℕ) (b : Bool) :=
  fun n => boxes p (a n) (r n) b

theorem compare_cut (h : PhaseInputs p) (hw : Encloses W s)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) (hr' : ∀ n, 0 < r n) (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ComparisonAt (sequence p a r b) (fun i => torusState p (a i) s) W C := by
  obtain ⟨C,hC,hc⟩ := Recenter.paired_cut h.spin h.comparison hw
  have h' := hc _ _ _ (Mesh.cube_exhausts ha hr hr')
    (fun i => (is_box p (a i) (r i) b).mixture)
  refine ⟨C,hC,fun ε he => ?_⟩
  filter_upwards [h' ε he] with i hi using fun F hf hb => (hi F hf hb).1

/-- The common coordinate list may be chosen to contain prescribed
smooth tests for every radius and every resolution. -/
theorem all_tests {ι : Type} [Countable ι] (u : ι → Test) :
    ∃ f : ℕ → Test, (∀ S, DenseOnSurface S f) ∧ ∀ i, ∃ j, f j = u i := by
  obtain ⟨g,hg⟩ := Tests.dense_all
  obtain ⟨t,eq⟩ := ((countable_range g).union (countable_range u)).exists_eq_range
    ⟨g 0,Or.inl ⟨0,rfl⟩⟩
  refine ⟨t,?_,fun i => ?_⟩
  · intro S φ
    obtain ⟨K,hK,hs,h⟩ := hg S φ
    refine ⟨K,hK,hs,fun ε hε => ?_⟩
    obtain ⟨i,hi,hb⟩ := h ε hε
    obtain ⟨j,hj⟩ : g i ∈ range t := by rw [← eq]; exact Or.inl ⟨i,rfl⟩
    exact ⟨j,by rw [hj]; exact hi,by rw [hj]; exact hb⟩
  · change u i ∈ range t
    rw [← eq]
    exact Or.inr ⟨i,rfl⟩

def Shared (D : Set Space) (E : Domain) (f : ℕ → Test) (j : Fin d → ℕ) : Prop :=
  ∀ i, tsupport (f (j i)) ∩ frontier D = tsupport (f (j i)) ∩ frontier E.val

theorem joint (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hp : LocallyNormal p P) (hd : Regular D) (dense : ∀ S, DenseOnSurface S f)
    (carry : Carries D {P | LocallyNormal p P} f γ) (hs : Shared D E f j)
    {K : Set Space} (hk : IsCompact K) (hK : K ⊆ chart s) (room : frontier E.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (ho : IsOpen W)
    (hw : frontier E.val ⊆ W) (he : Encloses W s)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) (hr' : ∀ n, 0 < r n)
    (bulk : LocalWeak (sequence p a r b) P)
    {H : Field → ℝ} (hh : Test01 (exterior D) H)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ 1) :
    Tendsto (fun n => ∫ X, g (lifted E s f j (a n) X) * H X
      ∂(sequence p a r b n).toMeasure) atTop
      (𝓝 (∫ X, g (fun i => γ X (j i)) * H X ∂P.toMeasure)) := by
  obtain ⟨ζ,hζ,carry',_⟩ := UnboundedTrace.common h heat E.property.1 (dense _)
  obtain ⟨C,hC,hcmp⟩ := compare_cut h he ha hr hr' b
  obtain ⟨_,_,approx⟩ := approximated_elsewhere carry' hζ.1 hp h heat hk hK room small hq ho hw
    ha hC hcmp (Or.inl rfl) j
  have hH : ContinuousObservable H :=
    ⟨hh.basic.1,⟨1,unit.norm hh.basic⟩,fun _ _ hx hy hl => hh.limit hx hy hl⟩
  have hz := JointTrace.product bulk approx hH hg hb
  have eq (i : Fin d) : (fun X => γ X (j i)) =ᵐ[P.toMeasure] fun X => ζ X (j i) :=
    UnboundedTrace.agree_on_patch h heat hd E.property.1 hp hp hp carry carry' rfl (hs i)
  have eq' : (∫ X, g (fun i => γ X (j i)) * H X ∂P.toMeasure) =
      ∫ X, H X * g (fun i => ζ X (j i)) ∂P.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr eq] with X hx
    rw [mul_comm, show (fun i => γ X (j i)) = fun i => ζ X (j i) from funext hx]
  rw [eq']
  exact hz.congr' (Eventually.of_forall fun n => integral_congr_ae
    (ae_of_all _ fun X => mul_comm _ _))

end GridPatch

end QuarticField
end
