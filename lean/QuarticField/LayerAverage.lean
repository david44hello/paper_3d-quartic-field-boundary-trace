-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceCover

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open BlockChart Comparison Split Buffered
variable {n R : ℕ} {p : Parameters}

def exteriorValues (n : ℕ) (hr : 0 < R) (φ : ↥(cube n (2*R)) → ℝ) : Pins (cube n R) :=
  fun j => φ (Shifted.layer (room_big n hr) j).val

def layerExpectation (p : Parameters) (n : ℕ) (hr : 0 < R)
    (F : (↥(cube n R) → ℝ) → ℝ) (φ : ↥(cube n (2*R)) → ℝ) :=
  ∫ x, F x ∂(cutPinned p n (cube n R) (exteriorValues n hr φ)).toMeasure

theorem layer_observed (p : Parameters) (n : ℕ) (hr : 0 < R) (F : (↥(cube n R) → ℝ) → ℝ) :
    observed n (centers R) (layerExpectation p n hr F) := by
  intro φ ψ he
  have eq : exteriorValues n hr φ = exteriorValues n hr ψ := by
    funext j
    apply he
    change inCells n (centers R) (j.val + 0)
    rw [add_zero]
    exact cover j.property
  rw [layerExpectation,eq]
  rfl

theorem layer_meas (p : Parameters) (hr : 0 < R) {F : (↥(cube n R) → ℝ) → ℝ}
    (hf : Measurable F) : Measurable (layerExpectation p n hr F) := by
  let I := ↥(cube n (2*R))
  let η := fixedPins n (2*R) false
  let d := Shifted.chart (room_big n hr) p n η
  let J := Cut.freeBonds n (cube n (2*R))
  let h := PinOrder.source p n (cube n (2*R)) η
  have hm := conditional_measurable d.A J h (quad p n I) (quartic p n I)
    (qpos p n) (range_meas _ (mesh n)) (hf.comp d.measurable)
  have eq : layerExpectation p n hr F =
      Split.conditional d.A J h (quad p n I) (quartic p n I) (rangeSet (In d.A) (mesh n))
        (F ∘ d.read) ∘ right d.A := funext fun φ => (d.transport F (right d.A φ)).symm
  rw [eq]
  exact hm.comp (right_measurable _)

theorem layer_range (p : Parameters) (hr : 0 < R) {F : (↥(cube n R) → ℝ) → ℝ}
    (hb : ∀ x, F x ∈ Icc 0 1) (φ) : layerExpectation p n hr F φ ∈ Icc 0 1 := by
  let μ := (cutPinned p n (cube n R) (exteriorValues n hr φ)).toMeasure
  have ht := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := 1)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at ht
  exact ⟨integral_nonneg fun x => (hb x).1,(abs_le.mp ht).2⟩

theorem layer_replace (p : Parameters) (hr : 0 < R) {F : (↥(cube n R) → ℝ) → ℝ}
    (hf : Measurable F) (hb : ∀ x, F x ∈ Icc 0 1) (η : Pins (cube n (2*R))) :
    let μ := (cutPinned p n (cube n (2*R)) η).toMeasure
    (∫ φ, F (inBox φ) ∂μ) = ∫ φ, layerExpectation p n hr F φ ∂μ := by
  let d := Shifted.chart (room_big n hr) p n η
  have hd : inBox = d.read := by
    funext φ i
    change φ (Shifted.expand i) = φ (Shifted.sites (room_big n hr) i).val
    apply congrArg φ
    apply Subtype.ext
    exact (add_zero i.val).symm
  have ht := (d.replace (fun i j => Cut.bonds_symm n i.val j.val) hf (M := 1)
    (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2)).1
  rw [Shifted.pin_eq] at ht
  dsimp only
  rw [hd]
  exact ht

/-- The exterior layer of Q_R carries the whole comparison cost. -/
theorem layer_comparison {D : ℝ} (h : SeparatedTests p n D) (hr : 0 < R)
    {F : (↥(cube n R) → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Icc 0 1)
    {η ζ : Pins (cube n (2*R))} (hη : admissible n η) (hζ : admissible n ζ) :
    (∫ φ, F (inBox φ) ∂(cutPinned p n (cube n (2*R)) η).toMeasure) ≤
      Real.exp (D*(centers R).card) *
        (∫ φ, F (inBox φ) ∂(cutPinned p n (cube n (2*R)) ζ).toMeasure) := by
  rw [layer_replace p hr hf hb η,layer_replace p hr hf hb ζ]
  exact h.pinned_le (fits_big n hr) (buffer n hr) (layer_meas p hr hf) (layer_range p hr hb)
    (layer_observed _ _ _ _) hη hζ

end BoundaryCost

end QuarticField
end
