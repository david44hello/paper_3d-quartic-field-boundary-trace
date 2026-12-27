-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered TorusChart

/-- A cube of side 1/4, with center c/4, and its closed 1/4 buffer.
Coordinates here are lifts. -/
def cell (n : ℕ) (c z : Site) := ∀ i, |4 * point n z i - c i| ≤ 1/2

def buffered (n : ℕ) (C : Finset Site) (B : Finset Site) :=
  ∀ c ∈ C, ∀ z : Site, (∀ i, |4 * point n z i - c i| ≤ 3/2) → z ∈ B

def inCells (n : ℕ) (C : Finset Site) (z : Site) : Prop := ∃ c ∈ C, cell n c z

def observed {B : Finset Site} (n : ℕ) (C : Finset Site) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ φ ψ, (∀ i : ↥B, inCells n C i.val → φ i = ψ i) → F φ = F ψ

/-- The part of the fixed-distance proposition used at side 1/4.
Here all sites outside A are conditioned, including values at the cutoff.
This is an open step of Section 2. -/
def SeparatedTests (p : Parameters) (n : ℕ) (D : ℝ) : Prop :=
  ∀ s (A : Torus n s → Prop) (C : Finset Site),
    (∀ c ∈ C, ∀ z : Site, (∀ i, |4 * point n z i - c i| ≤ 3/2) → A (Critical.wrap n s z)) →
    ∀ F : (Torus n s → ℝ) → ℝ, Measurable F → (∀ x, F x ∈ Icc 0 1) →
    (∀ φ ψ, (∀ z, inCells n C z → φ (Critical.wrap n s z) = ψ (Critical.wrap n s z)) →
      F φ = F ψ) →
    ∀ y ∈ rangeSet (Out A) (mesh n), ∀ y' ∈ rangeSet (Out A) (mesh n),
    let E := Split.conditional A (interaction n adj) (Laplace.constant n s p.field)
      (quad p n _) (quartic p n _) (rangeSet (In A) (mesh n)) F
    E y ≤ Real.exp (D*C.card) * E y'

def QuarterComparison (p : Parameters) : Prop :=
  ∃ D, 0 ≤ D ∧ ∀ᶠ n in atTop, SeparatedTests p n D

variable {p : Parameters} {n s : ℕ} {B C : Finset Site} {D : ℝ}

theorem pins_extend (fit : Fits n s B) (p : Parameters) {η : Pins B} (ha : admissible n η) :
    ∃ y ∈ rangeSet (Out (TorusChart.inside (n := n) (s := s) B)) (mesh n),
      (TorusChart.chart fit p).pin y = η := by
  let e := TorusChart.layer fit
  let y := Function.extend e η (fun _ => (0:ℝ))
  have he (j) : y (e j) = η j := (TorusChart.injective fit).extend_apply _ _ _
  refine ⟨y,?_,funext he⟩
  intro i _
  rw [one_div]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [he]; exact ha j
  · have hz : y i = 0 := Function.extend_apply' _ _ _ hi
    rw [hz,abs_zero]
    exact (inv_pos.mpr (mesh_pos n)).le

theorem SeparatedTests.pinned_le (h : SeparatedTests p n D) (fit : Fits n s B)
    (buf : buffered n C B) {F : (↥B → ℝ) → ℝ} (hf : Measurable F)
    (hb : ∀ x, F x ∈ Icc 0 1) (ho : observed n C F)
    {η ζ : Pins B} (hη : admissible n η) (hζ : admissible n ζ) :
    (∫ φ, F φ ∂(cutPinned p n B η).toMeasure) ≤
      Real.exp (D*C.card) * (∫ φ, F φ ∂(cutPinned p n B ζ).toMeasure) := by
  let d := TorusChart.chart fit p
  obtain ⟨y,hy,ey⟩ := pins_extend fit p hη
  obtain ⟨z,hz,ez⟩ := pins_extend fit p hζ
  have ha (c) (hc : c ∈ C) (u : Site) (hu : ∀ i, |4 * point n u i - c i| ≤ 3/2) :
      d.A (Critical.wrap n s u) := by
    have hmem := buf c hc u hu
    change Critical.coord (Critical.wrap n s u) ∈ B
    rw [show Critical.coord (Critical.wrap n s u) = u from fit.free ⟨u,hmem⟩]
    exact hmem
  have hh := h s d.A C ha (F ∘ d.read) (hf.comp d.measurable) (fun _ => hb _)
    (fun φ ψ eq => ho (d.read φ) (d.read ψ) fun i hi => eq i.val hi) y hy z hz
  change d.pin y = η at ey
  change d.pin z = ζ at ez
  rw [← ey,← ez]
  exact ((d.transport F y).symm.trans_le hh).trans_eq
    (congrArg (Real.exp (D*C.card) * ·) (d.transport F z))

end Comparison

end QuarticField
end
