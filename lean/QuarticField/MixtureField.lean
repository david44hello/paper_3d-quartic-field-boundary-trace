-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MixIntegral
public import QuarticField.PinOrder
public import QuarticField.RecoverSpin

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QuarticField.Mixture

/-- First average the pinned laws on the finite spin space. -/
def spinLaw (p : Parameters) (n : ℕ) (B : Finset Site) (ν : ProbabilityMeasure (Pins B)) :
    ProbabilityMeasure (↥B → ℝ) :=
  ⟨ν.toMeasure.bind (fun η => (pinned p n B η).toMeasure), by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (MixIntegral.pinned_measurable p n B).aemeasurable]
    simp⟩

def state (p : Parameters) (n : ℕ) (B : Finset Site) (ν : ProbabilityMeasure (Pins B)) : State :=
  (spinLaw p n B ν).map (boxField n B)

theorem state_apply (p : Parameters) (n : ℕ) (B : Finset Site) (ν : ProbabilityMeasure (Pins B))
    (A : Set Field) (hA : MeasurableSet A) :
    (state p n B ν).toMeasure A =
      ∫⁻ η, (pinned p n B η).toMeasure (boxField n B ⁻¹' A) ∂ν.toMeasure := by
  rw [state, ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_boxField n B) hA]
  exact Measure.bind_apply (measurable_boxField n B hA)
    (MixIntegral.pinned_measurable p n B).aemeasurable

theorem of_pins (p : Parameters) (n : ℕ) (B : Finset Site) (ν : ProbabilityMeasure (Pins B))
    (ha : ∀ᵐ η ∂ν.toMeasure, admissible n η) : Mixture p n B (state p n B ν) :=
  ⟨ν,ha,state_apply p n B ν⟩

/-- Each pin mixture is the image of one probability measure on spins,
so its lift to the locally H⁻³ fields needs no choice of a lift for each pin. -/
theorem fieldLaw {p : Parameters} {n : ℕ} {B : Finset Site} {P : State}
    (h : Mixture p n B P) : FieldLaw P := by
  obtain ⟨ν,_,hm⟩ := h
  have he : P = state p n B ν := by
    apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    exact (hm A hA).trans (state_apply p n B ν A hA).symm
  rw [he]
  exact Evaluation.box_law n B (spinLaw p n B ν)

variable {B : Finset Site} {n : ℕ} {η ζ : Pins B}

/-- Equal weights on two boundary configurations. -/
def fairPins (η ζ : Pins B) : ProbabilityMeasure (Pins B) :=
  ⟨ENNReal.ofReal (1/2) • Measure.dirac η + ENNReal.ofReal (1/2) • Measure.dirac ζ, by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

theorem fair_atom (hne : η ≠ ζ) :
    (fairPins η ζ).toMeasure {η} = ENNReal.ofReal (1/2) := by
  simp [fairPins, hne.symm]

theorem fair_admissible (hη : admissible n η) (hζ : admissible n ζ) :
    ∀ᵐ ξ ∂(fairPins η ζ).toMeasure, admissible n ξ := by
  apply ae_add_measure_iff.mpr
  constructor
  · apply Measure.ae_smul_measure
    rwa [ae_dirac_eq]
  · apply Measure.ae_smul_measure
    rwa [ae_dirac_eq]

theorem fair_mix (p : Parameters) (n : ℕ) (η ζ : Pins B) :
    Mix (pinnedField p n B η) (pinnedField p n B ζ) (state p n B (fairPins η ζ)) (1/2) := by
  unfold Mix
  ext A hA
  rw [state_apply _ _ _ _ _ hA, add_apply, smul_apply, smul_apply, pinnedField, pinnedField,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_boxField n B) hA, Measure.map_apply (measurable_boxField n B) hA,
    show (1:ℝ) - 1/2 = 1/2 by norm_num]
  have hν : (fairPins η ζ).toMeasure =
      ENNReal.ofReal (1/2) • Measure.dirac η + ENNReal.ofReal (1/2) • Measure.dirac ζ := rfl
  simp only [hν, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem recover_box (n : ℕ) (B : Finset Site) :
    ∃ r : Field → (↥B → ℝ), Measurable r ∧ r ∘ boxField n B = id := by
  refine ⟨fun X i => X (RecoverSpin.spinTest n i.val) / mesh n ^ 3, ?_, ?_⟩
  · exact Measurable.of_eval fun i => (measurable_pi_apply _).div_const _
  funext φ i
  change boxField n B φ (RecoverSpin.spinTest n i.val) / mesh n ^ 3 = φ i
  rw [boxField, Finset.sum_eq_single i, RecoverSpin.spinTest_point, ite_eq_left rfl,
    one_mul, mul_div_cancel_left₀ _ (pow_pos (mesh_pos n) 3).ne']
  · intro j _ hji
    rw [RecoverSpin.spinTest_point, ite_eq_right (mt Subtype.ext hji), zero_mul]
  · simp

/-- A change of the incoming field is detectable even after the spins
are mapped into distributions. The first and third moments recover the source. -/
theorem source_eq_of_pinnedField_eq {p : Parameters}
    (he : pinnedField p n B η = pinnedField p n B ζ) :
    PinOrder.source p n B η = PinOrder.source p n B ζ := by
  obtain ⟨r,hr,hrec⟩ := recover_box n B
  have hmap (ξ : Pins B) : (pinnedField p n B ξ).toMeasure.map r = (pinned p n B ξ).toMeasure := by
    rw [pinnedField, ProbabilityMeasure.toMeasure_map, Measure.map_map hr (measurable_boxField n B),
      hrec, Measure.map_id]
  have hμ : (pinned p n B η).toMeasure = (pinned p n B ζ).toMeasure := by
    rw [← hmap, he, hmap]
  funext i
  have eq (ξ : Pins B) :
      4 * (p.coupling * mesh n^3) * (∫ x, x i ^ 3 ∂(pinned p n B ξ).toMeasure) =
        PinOrder.source p n B ξ i - diagonal p n * (∫ x, x i ∂(pinned p n B ξ).toMeasure) +
          ∑ j, Cut.freeBonds n B i j * (∫ x, x j ∂(pinned p n B ξ).toMeasure) :=
    Cut.motion (Cut.freeBonds n B) (PinOrder.source p n B ξ) (fun _ => diagonal p n)
      (fun _ => p.coupling * mesh n^3) (fun x y => Cut.bonds_symm n x.val y.val)
      (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i
  have h := eq η
  rw [hμ] at h
  exact sub_left_inj.mp (add_right_cancel (h.symm.trans (eq ζ)))

/-- A one-site box at mesh 1/2. With equal probability either every pin
vanishes or the positive first neighbor has value one. The two component
field laws are distinct for every parameter choice. -/
theorem one_site (p : Parameters) :
    ∃ η ζ : Pins {0}, η ≠ ζ ∧
      (fairPins η ζ).toMeasure {η} = ENNReal.ofReal (1/2) ∧
      (∀ᵐ ξ ∂(fairPins η ζ).toMeasure, admissible 0 ξ) ∧
      pinnedField p 0 {0} η ≠ pinnedField p 0 {0} ζ ∧
      Mix (pinnedField p 0 {0} η) (pinnedField p 0 {0} ζ)
        (state p 0 {0} (fairPins η ζ)) (1/2) ∧
      Mixture p 0 {0} (state p 0 {0} (fairPins η ζ)) ∧
      FieldLaw (state p 0 {0} (fairPins η ζ)) := by
  let u := shift (0 : Site) 0 1
  have hu : u ∈ exteriorSites {0} := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0,by simp,
      Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_insert_self _ _⟩⟩,?_⟩
    rw [Finset.mem_singleton]
    intro he
    have h := congrFun he 0
    simp [u,shift] at h
  let i : ↥({0} : Finset Site) := ⟨0,by simp⟩
  let j : ↥(exteriorSites {0}) := ⟨u,hu⟩
  let η : Pins {0} := 0
  let ζ : Pins {0} := Pi.single j 1
  have hη : admissible 0 η := by intro k; norm_num [η,mesh_one]
  have hζ : admissible 0 ζ := by
    intro k
    by_cases h : k = j <;> norm_num [ζ,h,mesh_one]
  have he : η ≠ ζ := by
    intro h
    have := congrFun h j
    simp [η,ζ] at this
  have ha := fair_admissible hη hζ
  have hm := of_pins p 0 {0} _ ha
  refine ⟨η,ζ,he,fair_atom he,ha,?_,fair_mix p 0 η ζ,hm,hm.fieldLaw⟩
  intro h
  have hsrc := congrFun (source_eq_of_pinnedField_eq h) i
  have hadj : adj i.val j.val := by
    refine ⟨0,.inl ?_,fun k hk => ?_⟩
    · simp [i,j,u,shift]
    · simp [i,j,u,shift,hk]
  have hw : interaction 0 adj i.val j.val = mesh 0 := ite_eq_left hadj
  have hsum : (∑ k, interaction 0 adj i.val k.val * ζ k) = mesh 0 := by
    rw [Finset.sum_eq_single j]
    · simp [ζ,hw]
    · intro k _ hk
      simp [ζ,hk]
    · simp
  simp only [PinOrder.source,hsum,η,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at hsrc
  linarith only [hsrc,mesh_pos 0]

end QuarticField.Mixture
end
