-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.RestrictedKernel
public import QuarticField.CutExpectation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace Buffered
open Split

/-- A finite volume and a chosen block A. S contains A and its
exterior layer. All cardinality errors count only sites in S. -/
structure Window (n : ℕ) (I : Type) [Fintype I] where
  J : I → I → ℝ
  h : I → ℝ
  symm : ∀ i j, J i j = J j i
  nn : ∀ i j, 0 ≤ J i j
  degree : ∀ i, ∑ j, J i j ≤ 6*mesh n
  cap : Cut.FieldCap J h (mesh n)
  A : I → Prop
  S : Finset I
  subset : ∀ i, A i → i ∈ S
  buffer : ∀ i j, A i → j ∉ S → J i j = 0

variable {n : ℕ} {I : Type} [Fintype I]

def Window.full (W : Window n I) (p : Parameters) :=
  Cut.volumeLaw W.J W.h (mesh n) p.coupling (p.bare n)

def Window.inner (W : Window n I) : Set (In W.A → ℝ) :=
  Cut.admitted (mesh n) Finset.univ

def Window.outer (W : Window n I) : Set (Out W.A → ℝ) :=
  {y | ∀ i, i.val ∈ W.S → |y i| ≤ 1/mesh n}

omit [Fintype I] in
theorem qpos (p : Parameters) (n : ℕ) (i : I) : 0 < quartic p n I i :=
  mul_pos p.positive (pow_pos (mesh_pos _) _)

def Window.given (W : Window n I) (p : Parameters) (F : (I → ℝ) → ℝ) :=
  conditional W.A W.J W.h (quad p n I) (quartic p n I) W.inner F

def Window.localCut (W : Window n I) (p : Parameters) :=
  normalized (W.full p) (Cut.admitted (mesh n) W.S)

variable (W : Window n I) (p : Parameters)

theorem Window.inner_meas : MeasurableSet W.inner := Cut.measurable_admitted _ _

theorem Window.outer_meas : MeasurableSet W.outer := by
  unfold outer
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem Window.split_cut : Cut.admitted (mesh n) W.S = joint W.A W.inner W.outer := by
  ext φ
  constructor
  · intro h
    exact ⟨fun i _ => h i.val (W.subset _ i.property), fun i hi => h i.val hi⟩
  · intro h i hi
    by_cases ha : W.A i
    · exact h.1 ⟨i,ha⟩ (Finset.mem_univ _)
    · exact h.2 ⟨i,ha⟩ hi

theorem Window.prob : IsProbabilityMeasure (W.full p) :=
  isProbabilityMeasure_gibbsMeasure W.J W.h (quad p n I) (quartic p n I) (qpos p n)

theorem Window.local_prob : IsProbabilityMeasure (W.localCut p) := by
  have := W.prob p
  exact normalized_prob (W.full p)
    (pos_of_ne_zero fun he => (Cut.admitted_pos (mesh_pos n) p.positive
      (p.bare n) W.J W.h W.S).ne' ((measureReal_eq_zero_iff (measure_ne_top (W.full p) _)).mpr he))

theorem Window.fibre_pos (y : Out W.A → ℝ) :
    0 < Split.law W.A W.J W.h (quad p n I) (quartic p n I) y W.inner := by
  have := law_prob W.A W.J W.h (quad p n I) (quartic p n I) (qpos p n) y
  refine pos_of_ne_zero fun he => ?_
  have ht := Cut.admitted_pos (mesh_pos n) p.positive (p.bare n)
    (Jl W.A W.J) (Split.source W.A W.J W.h y) Finset.univ
  exact ht.ne' ((measureReal_eq_zero_iff (measure_ne_top (Split.law W.A W.J W.h (quad p n I) (quartic p n I) y) W.inner)).mpr he)

theorem Window.replaces {F : (I → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1) :
    (∫ x, F x ∂W.localCut p) = ∫ x, W.given p F (right W.A x) ∂W.localCut p := by
  unfold localCut
  rw [W.split_cut]
  exact cut_resample W.A W.J W.h (quad p n I) (quartic p n I) W.symm (qpos p n)
    W.inner_meas W.outer_meas (W.fibre_pos p) hf hb

theorem Window.boundary_good :
    ∀ᵐ φ ∂W.localCut p, right W.A φ ∈ W.outer := by
  unfold localCut
  rw [W.split_cut]
  refine Measure.ae_smul_measure ?_ _
  exact (ae_restrict_mem (joint_measurable W.A W.inner_meas W.outer_meas)).mono fun _ h => h.2

theorem Window.given_integrable {F : (I → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1) :
    Integrable (fun x => W.given p F (right W.A x)) (W.localCut p) := by
  have := W.local_prob p
  have hm := conditional_measurable W.A W.J W.h (quad p n I) (quartic p n I) (qpos p n)
    W.inner_meas hf
  refine Integrable.of_bound (hm.comp (right_measurable W.A)).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  exact conditional_bound W.A W.J W.h (quad p n I) (quartic p n I) (qpos p n)
    (W.fibre_pos p) hb _

end Buffered

end QuarticField
end
