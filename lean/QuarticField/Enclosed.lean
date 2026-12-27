-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Quarter

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Buffered
open BlockChart Split Finset
variable {n : ℕ} {p : Parameters} {B : Finset Site}

/-- An uncut marginal in a common local chart, including the exact
identity of the conditional cut law. The index type can vary. -/
def Enclosed (p : Parameters) (n : ℕ) (B : Finset Site)
    (P : ProbabilityMeasure (↥B → ℝ)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (W : Window n I) (f : (I → ℝ) → (↥B → ℝ)),
    W.S.card ≤ 7*B.card ∧ Measurable f ∧ P.toMeasure = (W.full p).map f ∧
    ∀ y ∈ W.outer, ∃ η : Pins B, admissible n η ∧
      ∀ F : (↥B → ℝ) → ℝ, W.given p (F ∘ f) y = ∫ φ, F φ ∂(cutPinned p n B η).toMeasure

section Chart
variable {I : Type} [Fintype I] {J : I → I → ℝ} {h : I → ℝ}

def enclosedWindow (d : Chart p n B J h)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n) (hc : Cut.FieldCap J h (mesh n)) :
    Window n I where
  J := J
  h := h
  symm := sym
  nn := nn
  degree := hd
  cap := hc
  A := d.A
  S := ringSet J (Finset.univ.filter d.A)
  subset i hi := Finset.mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hi⟩))
  buffer i j hi hj := by
    by_contra hne
    exact hj (Finset.mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hne⟩⟩)))

theorem enclosed_of_chart (d : Chart p n B J h)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n) (hc : Cut.FieldCap J h (mesh n))
    (hj : ∀ i j, J i j ≠ 0 → J i j = mesh n)
    (hy : ∀ y : Out d.A → ℝ, (∀ i : ↥B, ∀ j : Out d.A,
      J (d.e i).val j.val ≠ 0 → |y j| ≤ (mesh n)⁻¹) → admissible n (d.pin y))
    (P : ProbabilityMeasure (I → ℝ))
    (hp : P.toMeasure = Cut.volumeLaw J h (mesh n) p.coupling (p.bare n)) :
    Enclosed p n B (P.map d.read) := by
  let W := enclosedWindow d sym nn hd hc
  refine ⟨I,inferInstance,W,d.read,?_,d.measurable,?_,?_⟩
  · have he : (Finset.univ.filter d.A).card = B.card := by
      rw [← Fintype.card_subtype, ← Fintype.card_congr d.e, Fintype.card_coe]
    exact (ring_size (Finset.univ.filter d.A) hj hd).trans_eq (by rw [he])
  · rw [ProbabilityMeasure.toMeasure_map,hp]
    rfl
  · intro y hgood
    refine ⟨d.pin y,hy y ?_,fun F => d.transport F y⟩
    intro i j he
    rw [← one_div]
    exact hgood j (by_contra fun hnot => he (W.buffer _ _ (d.e i).property hnot))

end Chart

theorem strength {A : Type} [Ring A] (i j : Fin 3 → A)
    (h : interaction n adj i j ≠ 0) : interaction n adj i j = mesh n := by
  unfold interaction at *
  split at h
  · exact ite_eq_left (by assumption)
  · contradiction

theorem box {D : Finset Site} {d : Site} (room : Shifted.Room B D d)
    {η : Pins D} (ha : admissible n η) (hs : |p.field| ≤ (mesh n^2)⁻¹) :
    Enclosed p n B ((pinned p n D η).map (Shifted.chart room p n η).read) := by
  have hdis : Disjoint D (exteriorSites D) := Finset.disjoint_left.mpr
    fun _ hi hj => (mem_sdiff.mp hj).2 hi
  refine enclosed_of_chart (Shifted.chart room p n η) (fun _ _ => Cut.bonds_symm _ _ _)
    (fun _ _ => Cut.bonds_nonneg _ _ _) (Cut.row_cap n D)
    (Cut.effective_cap hdis (g := fun _ => p.field) (fun _ => hs) ha)
    (fun _ _ => strength _ _) ?_ (pinned p n D η) rfl
  intro y hy j
  obtain ⟨i,hi,he⟩ := TorusChart.exterior_neighbor j.property
  apply hy ⟨i,hi⟩ (Shifted.layer room j)
  change interaction n adj (i+d) (j.val+d) ≠ 0
  rw [Shifted.bond,interaction,ite_eq_left he]
  exact (mesh_pos _).ne'

theorem torus {s : ℕ} (fit : TorusChart.Fits n s B) (hs : |p.field| ≤ (mesh n^2)⁻¹) :
    Enclosed p n B ((periodic p n s).map (TorusChart.chart fit p).read) := by
  have hd : ∀ i : Torus n s, ∑ j, interaction n adj i j ≤ 6*mesh n :=
    fun i => Cut.bonds_le n i Finset.univ
  have hc : Cut.FieldCap (interaction n adj) (Laplace.constant n s p.field) (mesh n) := by
    intro i
    have ha := mesh_pos n
    have hr := (div_le_iff₀ ha).mpr (hd i)
    rw [Laplace.constant,abs_mul,abs_of_pos (pow_pos ha _)]
    exact (mul_le_mul_of_nonneg_left hs (pow_pos ha _).le).trans
      ((show mesh n^3 * (mesh n^2)⁻¹ = mesh n by field_simp).trans_le
        (le_add_of_nonneg_right (sub_nonneg.mpr hr)))
  refine enclosed_of_chart (TorusChart.chart fit p) (Cut.bonds_symm _) (Cut.bonds_nonneg _)
    hd hc (strength) ?_ (periodic p n s) (Laplace.periodic_eq p n s p.field)
  intro y hy j
  obtain ⟨i,hi,he⟩ := TorusChart.exterior_neighbor j.property
  apply hy ⟨i,hi⟩ (TorusChart.layer fit j)
  change interaction n adj (Critical.wrap n s i) (Critical.wrap n s j.val) ≠ 0
  rw [interaction,ite_eq_left (TorusChart.edge he)]
  exact (mesh_pos _).ne'

end Buffered

end QuarticField
end
