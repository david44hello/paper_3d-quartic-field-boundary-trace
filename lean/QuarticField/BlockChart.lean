-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Reindex
public import QuarticField.PartitionCut
public import QuarticField.Influence

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BlockChart
open Split Buffered Comparison
variable {I : Type} [Fintype I] {p : Parameters} {n : ℕ} {B : Finset Site}
  {J : I → I → ℝ} {h : I → ℝ}

/-- Identify a subvolume, with its incoming field, in the coordinates of a
finite lattice set. Only the exterior values enter the pin function. -/
structure Chart (p : Parameters) (n : ℕ) (B : Finset Site)
    (J : I → I → ℝ) (h : I → ℝ) where
  A : I → Prop
  e : ↥B ≃ In A
  pin : (Out A → ℝ) → Pins B
  good : ∀ y ∈ rangeSet (Out A) (mesh n), admissible n (pin y)
  bonds : ∀ i j, J (e i).val (e j).val = Cut.freeBonds n B i j
  fields : ∀ y i, Split.source A J h y (e i) = PinOrder.source p n B (pin y) i

variable (c : Chart p n B J h)

def Chart.read (φ : I → ℝ) (i : ↥B) := φ (c.e i).val

theorem Chart.measurable : Measurable c.read :=
  Measurable.of_eval (fun i => measurable_pi_apply (c.e i).val)

theorem Chart.transport (F : (↥B → ℝ) → ℝ) (y : Out c.A → ℝ) :
    conditional c.A J h (quad p n I) (quartic p n I) (rangeSet (In c.A) (mesh n))
      (F ∘ c.read) y = ∫ φ, F φ ∂(cutPinned p n B (c.pin y)).toMeasure := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) c.e
  have hT (x : ↥B → ℝ) (i) : T x (c.e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) c.e x i
  have he (x) : T x ∈ rangeSet (In c.A) (mesh n) ↔ x ∈ cutEvent n B := by
    constructor
    · intro hx i
      simpa only [hT, one_div] using hx (c.e i) (Finset.mem_univ _)
    · intro hx j _
      obtain ⟨i,rfl⟩ := c.e.surjective j
      simpa only [hT,one_div] using hx i
  have eq (x) : c.read (join c.A (T x) y) = x := by
    funext i
    rw [Chart.read, join_left, hT]
  refine Reindex.cut c.e (J := Cut.freeBonds n B) (K := Jl c.A J)
    (h := PinOrder.source p n B (c.pin y)) (g := Split.source c.A J h y)
    (r := quad p n ↥B) (l := quartic p n ↥B)
    (s := left c.A (quad p n I)) (m := left c.A (quartic p n I))
    c.bonds (c.fields y) (fun _ => rfl) (fun _ => rfl) (qpos p n)
    (cut_measurable _ _) (range_meas _ _) he
    (F := fun x => F (c.read (join c.A x y))) (G := F) (fun x => congrArg F (eq x))

def cutVolume (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :=
  normalized (Cut.volumeLaw J h (mesh n) p.coupling (p.bare n)) (rangeSet I (mesh n))

theorem pos (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :
    0 < Cut.volumeLaw J h (mesh n) p.coupling (p.bare n) (rangeSet I (mesh n)) := by
  have hp : IsProbabilityMeasure (Cut.volumeLaw J h (mesh n) p.coupling (p.bare n)) :=
    LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure J h (quad p n I) (quartic p n I)
      (qpos p n)
  exact pos_of_ne_zero fun he => (Cut.admitted_pos (mesh_pos n) p.positive
    (p.bare n) J h Finset.univ).ne' ((measureReal_eq_zero_iff (by finiteness)).mpr he)

theorem prob (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :
    IsProbabilityMeasure (cutVolume p n J h) := by
  have hp : IsProbabilityMeasure (Cut.volumeLaw J h (mesh n) p.coupling (p.bare n)) :=
    LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure J h (quad p n I) (quartic p n I)
      (qpos p n)
  exact normalized_prob _ (pos p n J h)

/-- Bounded tests inside a cut volume can be replaced by their cut pinned
expectation, with no modification of the law of the exterior coordinates. -/
theorem Chart.replace (sym : ∀ i j, J i j = J j i)
    {F : (↥B → ℝ) → ℝ} (hf : Measurable F) {M : ℝ} (hb : ∀ φ, |F φ| ≤ M) :
    let μ := cutVolume p n J h
    let E := fun φ => ∫ x, F x ∂(cutPinned p n B (c.pin (right c.A φ))).toMeasure
    (∫ φ, F (c.read φ) ∂μ) = (∫ φ, E φ ∂μ) ∧ Integrable E μ ∧
      ∀ᵐ φ ∂μ, admissible n (c.pin (right c.A φ)) := by
  have hp := prob p n J h
  have ht (y : Out c.A → ℝ) :
      0 < Split.law c.A J h (quad p n I) (quartic p n I) y (rangeSet (In c.A) (mesh n)) :=
    pos p n (Jl c.A J) (Split.source c.A J h y)
  have hm := hf.comp c.measurable
  have hu (φ) : |(F ∘ c.read) φ| ≤ M := hb _
  dsimp only
  simp_rw [← c.transport F]
  refine ⟨?_, ?_, ?_⟩
  · unfold cutVolume
    rw [all_split c.A]
    exact cut_resample c.A J h (quad p n I) (quartic p n I) sym (qpos p n)
      (range_meas _ _) (range_meas _ _) ht hm hu
  · have hmeas := conditional_measurable c.A J h (quad p n I) (quartic p n I)
      (qpos p n) (range_meas _ (mesh n)) hm
    refine Integrable.of_bound (hmeas.comp (right_measurable c.A)).aestronglyMeasurable M ?_
    exact ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]
      exact conditional_bound c.A J h (quad p n I) (quartic p n I) (qpos p n) ht hu _
  · unfold cutVolume
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (range_meas I (mesh n))] with φ hφ
    exact c.good _ (fun j _ => hφ j.val (Finset.mem_univ _))

open BoundaryCost

theorem Chart.between {R : ℕ} (d : Chart p n (cube n R) J h)
    (sym : ∀ i j, J i j = J j i) (i : ↥(cube n R)) :
    let m := ∫ φ, φ (d.e i).val ∂cutVolume p n J h
    mean p n R false i ≤ m ∧ m ≤ mean p n R true i := by
  let B := cube n R
  let F := (cutEvent n B).indicator (fun φ => φ i)
  have hf : Measurable F := (measurable_pi_apply i).indicator (cut_measurable n B)
  have hb (φ) : |F φ| ≤ (mesh n)⁻¹ := by
    by_cases hφ : φ ∈ cutEvent n B
    · rw [show F φ = φ i from Set.indicator_of_mem hφ _]
      exact hφ i
    · simp [F,hφ,(mesh_pos n).le]
  have eq (η : Pins B) : (∫ φ, F φ ∂(cutPinned p n B η).toMeasure) =
      ∫ φ, φ i ∂(cutPinned p n B η).toMeasure :=
    integral_congr_ae ((cut_support p n B η).mono fun _ hφ => Set.indicator_of_mem hφ _)
  have hbig : (∫ φ, F (d.read φ) ∂cutVolume p n J h) =
      ∫ φ, φ (d.e i).val ∂cutVolume p n J h := by
    apply integral_congr_ae
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (range_meas I (mesh n))] with φ hφ
    have hsmall : d.read φ ∈ cutEvent n B := fun j => by
      rw [← one_div]
      exact hφ (d.e j).val (Finset.mem_univ _)
    exact Set.indicator_of_mem hsmall _
  obtain ⟨hr,hi,hgood⟩ := d.replace sym (F := F) hf hb
  have hp := prob p n J h
  dsimp only
  rw [← hbig,hr]
  have ho {η ζ : Pins B} (hle : η ≤ ζ) :
      (∫ φ, φ i ∂(cutPinned p n B η).toMeasure) ≤ ∫ φ, φ i ∂(cutPinned p n B ζ).toMeasure :=
    (PinOrder.cut_increasing p n B hle).monotone (measurable_pi_apply i) (fun _ _ hh => hh i)
      (cut_integrable _ _ _ _ _) (cut_integrable _ _ _ _ _)
  constructor
  · refine le_trans (le_of_eq (show mean p n R false i =
        ∫ _φ, mean p n R false i ∂cutVolume p n J h by simp))
      (integral_mono_ae (integrable_const _) hi ?_)
    filter_upwards [hgood] with φ hφ
    rw [eq]
    exact ho (η := fixedPins n R false) (fun j => (abs_le.mp (hφ j)).1)
  · refine (integral_mono_ae hi (integrable_const (mean p n R true i)) ?_).trans_eq (by simp)
    filter_upwards [hgood] with φ hφ
    rw [eq]
    exact ho (ζ := fixedPins n R true) (fun j => (abs_le.mp (hφ j)).2)

end BlockChart

end QuarticField
end
