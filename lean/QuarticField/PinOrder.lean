-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FKG
public import QuarticField.CutBoxes
public import QuarticField.Atomic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Association LatticeGibbs.Quartic

/-- The cut pin law on spins, before the map to distributions. -/
def cutPinned (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    ProbabilityMeasure (↥B → ℝ) :=
  let μ := (pinned p n B η).toMeasure
  let E := cutEvent n B
  ⟨(μ E)⁻¹ • μ.restrict E, by
    constructor
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (cutEvent_pos p n B η).ne' (measure_ne_top μ E)⟩

def cutField (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) : State :=
  (cutPinned p n B η).map (boxField n B)

theorem cutField_law (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    FieldLaw (cutField p n B η) := Evaluation.box_law n B _

theorem CutBox.eq_cutField {p : Parameters} {n R : ℕ} {plus : Bool} {P : State}
    (h : CutBox p n R plus P) :
    P = cutField p n (cube n R) (fixedPins n R plus) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [h.2, cutField, ProbabilityMeasure.toMeasure_map]
  exact (Measure.map_smul _ (measurable_boxField _ _).aemeasurable).symm

namespace PinOrder
variable (p : Parameters) (n : ℕ) (B : Finset Site)

def source (η : Pins B) (x : ↥B) :=
  mesh n ^ 3 * p.field + ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y

theorem source_monotone : Monotone (source p n B) := by
  intro η ζ h x
  exact add_le_add le_rfl (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (Cut.bonds_nonneg n _ _))

theorem cut_stable : Stable (cutEvent n B) := by
  have he : cutEvent n B = Set.Icc (fun _ => -(mesh n)⁻¹) (fun _ => (mesh n)⁻¹) := by
    ext φ
    simp only [cutEvent, Set.mem_ofPred_eq, abs_le, Set.mem_Icc, Pi.le_def, forall_and]
  rw [he]
  exact stable_Icc _ _

theorem increasing {η ζ : Pins B} (hle : η ≤ ζ) :
    Related (pinned p n B η).toMeasure (pinned p n B ζ).toMeasure :=
  uncut (J := Cut.freeBonds n B) (r := fun _ => diagonal p n)
    (l := fun _ => p.coupling * mesh n^3) (fun _ _ => Cut.bonds_nonneg _ _ _)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) (source_monotone p n B hle)

theorem cut_increasing {η ζ : Pins B} (hle : η ≤ ζ) :
    Related (cutPinned p n B η).toMeasure (cutPinned p n B ζ).toMeasure := by
  have ht := restricted (J := Cut.freeBonds n B) (r := fun _ => diagonal p n)
    (l := fun _ => p.coupling * mesh n^3) (fun _ _ => Cut.bonds_nonneg _ _ _)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) (source_monotone p n B hle)
    (cut_measurable n B) (cut_stable n B)
  exact ht.scale ((pinned p n B η).toMeasure (cutEvent n B))⁻¹
    ((pinned p n B ζ).toMeasure (cutEvent n B))⁻¹

theorem box_monotone {F : Field → ℝ} (h : IncreasingCylinder F) :
    Monotone (F ∘ boxField n B) := by
  obtain ⟨_,f,g,hf,he,_,_,rfl⟩ := h
  intro φ ψ hφ
  refine he (fun i => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hφ x) (hf i (point n x.val)))
    (pow_pos (mesh_pos n) 3).le)

theorem meas {F : Field → ℝ} (h : IncreasingCylinder F) : Measurable F := by
  obtain ⟨_,f,g,_,_,hg,_,rfl⟩ := h
  exact hg.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (f i))

theorem map_order {μ ν : ProbabilityMeasure (↥B → ℝ)} (h : Related μ.toMeasure ν.toMeasure) :
    Below (μ.map (boxField n B)) (ν.map (boxField n B)) := by
  rw [Below.iff_expectation]
  intro F hf
  have hm := meas hf
  have hx := measurable_boxField n B
  have hi (P : ProbabilityMeasure (↥B → ℝ)) : Integrable (F ∘ boxField n B) P.toMeasure :=
    (integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable).mp (hf.integrable (P.map _))
  unfold expectation
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hx.aemeasurable hm.aestronglyMeasurable,
    integral_map hx.aemeasurable hm.aestronglyMeasurable]
  exact h.monotone (hm.comp hx) (box_monotone n B hf) (hi μ) (hi ν)

theorem field_order {η ζ : Pins B} (hle : η ≤ ζ) :
    Below (cutField p n B η) (cutField p n B ζ) :=
  map_order n B (cut_increasing p n B hle)

theorem uncut_order {η ζ : Pins B} (hle : η ≤ ζ) :
    Below ((pinned p n B η).map (boxField n B)) ((pinned p n B ζ).map (boxField n B)) :=
  map_order n B (increasing p n B hle)

theorem sandwich {R : ℕ} {P Q : State} (hp : CutBox p n R false P) (hq : CutBox p n R true Q)
    {η : Pins (cube n R)} (ha : admissible n η) :
    Below P (cutField p n (cube n R) η) ∧ Below (cutField p n (cube n R) η) Q := by
  rw [hp.eq_cutField, hq.eq_cutField]
  exact ⟨field_order _ _ _ (fun x => (abs_le.mp (ha x)).1),
    field_order _ _ _ (fun x => (abs_le.mp (ha x)).2)⟩

end PinOrder

end QuarticField
end
