-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalGeometry
public import QuarticField.GibbsKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open Split QuarticField.Geometry

variable {n s R : ℕ}

def shell (n s R : ℕ) :=
  Finset.univ.filter fun x : Torus n s => radius (coord x) = width n R

theorem shell_size (n s R : ℕ) :
    (shell n s R).card ≤ 26 * (width n R + 1)^2 :=
  shell_card coord coord_injective _

def good (n s R : ℕ) : Set (Out (inner (n := n) (s := s) R) → ℝ) :=
  {y | ∀ i, i.val ∈ shell n s R → |y i| ≤ threshold (mesh n)}

theorem good_measurable (n s R : ℕ) : MeasurableSet (good n s R) := by
  unfold good
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

def goodEvent (n s R : ℕ) := right (inner R) ⁻¹' good n s R

theorem goodEvent_measurable (n s R : ℕ) : MeasurableSet (goodEvent n s R) :=
  right_measurable _ (good_measurable n s R)

theorem bad_subset (n s R : ℕ) : (goodEvent n s R)ᶜ ⊆
    ⋃ i ∈ shell n s R, {φ | threshold (mesh n) < |φ i|} := by
  intro φ h
  change ¬(∀ i : Out (inner (n := n) (s := s) R),
    i.val ∈ shell n s R → |φ i.val| ≤ threshold (mesh n)) at h
  push Not at h
  obtain ⟨i,hi,hb⟩ := h
  exact Set.mem_iUnion.mpr ⟨i.val,Set.mem_iUnion.mpr ⟨hi,hb⟩⟩

def bonds (n s R : ℕ) : Core n s R → Core n s R → ℝ :=
  Jl (inner R) (interaction n adj)

def field (n s R : ℕ) (y : Out (inner (n := n) (s := s) R) → ℝ) :=
  source (inner R) (interaction n adj) 0 y

theorem cross_shell (hs : 8*R ≤ side s) (u : Core n s R)
    (v : Out (inner (n := n) (s := s) R)) (h : adj u.val v.val) :
    v.val ∈ shell n s R ∧ width n R ≤ radius (coord u.val) + 1 := by
  have hn := radius_neighbor (neighbor hs u.property h)
  have hv := v.property
  have hu := u.property
  unfold inner at hv hu
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,by omega⟩

theorem field_bound (hs : 8*R ≤ side s)
    {y : Out (inner (n := n) (s := s) R) → ℝ} (hy : y ∈ good n s R)
    (u : Core n s R) : |field n s R y u| ≤ 6*mesh n*threshold (mesh n) := by
  unfold field source
  rw [Pi.zero_apply, zero_add]
  have ha := mesh_pos n
  have ht : 0 ≤ threshold (mesh n) := (Real.rpow_pos_of_pos ha _).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : Out (inner (n := n) (s := s) R),
        interaction n adj u.val v.val * threshold (mesh n) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases e : adj u.val v.val
      · rw [abs_mul, abs_of_nonneg (Cut.bonds_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hy v (cross_shell hs u v e).1) (Cut.bonds_nonneg _ _ _)
      · simp [interaction,e]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ ht
      have h := Cut.bonds_le n u.val Finset.univ
      rw [← Fintype.sum_subtype_add_sum_subtype (inner R) (interaction n adj u.val)] at h
      exact (le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ => Cut.bonds_nonneg _ u.val j.val)).trans h

theorem field_ne (hs : 8*R ≤ side s)
    {y : Out (inner (n := n) (s := s) R) → ℝ}
    (u : Core n s R) (hu : field n s R y u ≠ 0) :
    width n R ≤ radius (coord u.val) + 1 := by
  by_contra h
  apply hu
  unfold field source
  rw [Pi.zero_apply, zero_add]
  refine Finset.sum_eq_zero fun v _ => ?_
  have he : ¬adj u.val v.val := fun e => h (cross_shell hs u v e).2
  simp [interaction,he]

def recenter (i : Core n s R) (u : Core n s R) := coord u.val - coord i.val

theorem recenter_inj (i : Core n s R) : Function.Injective (recenter i) := by
  intro u v h
  exact Subtype.ext (coord_injective (sub_left_inj.mp h))

theorem recenter_bonds (hs : 8*R ≤ side s) (i u v : Core n s R) :
    bonds n s R u v ≤ interaction n adj (recenter i u) (recenter i v) := by
  by_cases h : adj u.val v.val
  · obtain ⟨j,h1,h2⟩ := neighbor hs u.property h
    have he : adj (recenter i u) (recenter i v) := by
      refine ⟨j, ?_, fun k hk => by simp [recenter, h2 _ hk]⟩
      unfold recenter
      simp only [Pi.sub_apply]
      rcases h1 with h1|h1
      · left; rw [h1]; ring
      · right; rw [h1]; ring
    simp [bonds, Jl, interaction, h, he]
  · simpa only [bonds, Jl, interaction, ite_eq_right h] using
      Cut.bonds_nonneg n (recenter i u) (recenter i v)

theorem distant (hR : 8 ≤ R) (hs : 8*R ≤ side s) (w : Box (half n R))
    {y : Out (inner (n := n) (s := s) R) → ℝ} (u : Core n s R)
    (hu : field n s R y u ≠ 0) :
    (R:ℝ)/4 ≤ mesh n * radius (recenter (sample n s R (by omega) hs w) u) := by
  let i := sample n s R (by omega) hs w
  have h1 := field_ne hs u hu
  have h2 := radius_sub (recenter i u) (-coord i.val)
  have eq : recenter i u - -coord i.val = coord u.val := by unfold recenter; abel
  rw [eq, show radius (-coord i.val) = radius (coord i.val) by simp [radius]] at h2
  have h3 : radius (coord i.val) ≤ half n R := by
    unfold i; rw [sample_coord]; exact (Geometry.mem_cube _ _).mp w.property
  have h4 := twice_half n R
  have h5 : R ≤ width n R := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : (width n R : ℝ) ≤ 4 * (radius (recenter i u) : ℝ) := by
    exact_mod_cast (show width n R ≤ 4*radius (recenter i u) by omega)
  rw [← physical n R]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left h6 (mesh_pos n).le])

end Critical

end QuarticField
end
