-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.InteriorApproximation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open Critical

variable {p : Parameters} {K : Specification} {P : State} {F : Field → ℝ} {R m : ℕ}

/-- A pin can meet each linear objective separately. The index at which
this becomes possible may depend on the objective. -/
theorem one_direction (hf : ContinuousObservable F)
    (env : ∀ c δ : ℝ, 0 ≤ δ → (∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ) → |expectation P F - c| ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ η : Pins (cube n R), admissible n η ∧
      expectation P F ≤ expectation (pinnedField p n (cube n R) η) F + ε := by
  obtain ⟨M,hM⟩ := hf.2.1
  have bound (Q : State) : -M ≤ expectation Q F := by
    have hl (X) := (abs_le.mp (hM X)).1
    simpa only [expectation,integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (-M)) (Weak.obs_int (P := Q) hf) hl
  let v := expectation P F - ε
  let c := (v - M)/2
  let δ := (v + M)/2
  by_contra bad
  have ho : ∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ := by
    have often := not_eventually.mp bad
    refine often.mono fun n hn η ha => ?_
    have hu := lt_of_not_ge (fun h => hn ⟨η,ha,h⟩)
    have hl := bound (pinnedField p n (cube n R) η)
    unfold c δ v
    rw [abs_le]
    constructor <;> linarith only [hu,hl]
  obtain ⟨n,hn⟩ := ho.exists
  have hd := (abs_nonneg _).trans (hn _ (fixed_admissible n R true))
  have hu := (abs_le.mp (env c δ hd ho)).2
  unfold c δ v at hu
  linarith only [hu,he]

def objective {α : Type} (F : Fin m → α → ℝ) (a : Fin m → ℝ) (x : α) :=
  ∑ i, a i * F i x

theorem objective_bound {α : Type} {G : Fin m → α → ℝ}
    {M : Fin m → ℝ} (hb : ∀ i x, |G i x| ≤ M i) (a : Fin m → ℝ) (x : α) :
    |objective G a x| ≤ ∑ i, |a i| * M i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)

theorem objective_meas {α : Type} {s : MeasurableSpace α} {G : Fin m → α → ℝ}
    (hg : ∀ i, Measurable[s] (G i)) (a : Fin m → ℝ) : Measurable[s] (objective G a) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (hg i))

variable {G : Fin m → Field → ℝ}

theorem objective_obs (hg : ∀ i, IncreasingCylinder (G i)) (a : Fin m → ℝ) :
    ContinuousObservable (objective G a) := by
  choose M hm using fun i => (hg i).observable.2.1
  refine ⟨objective_meas (fun i => (hg i).observable.1) a,⟨_,objective_bound hm a⟩,?_⟩
  intro X Y hx hy h
  exact tendsto_finsetSum _ fun i _ => ((hg i).observable.2.2 X Y hx hy h).const_mul (a i)

theorem objective_integral (hg : ∀ i, IncreasingCylinder (G i)) (a : Fin m → ℝ) (Q : State) :
    expectation Q (objective G a) = ∑ i, a i * expectation Q (G i) := by
  unfold objective expectation
  rw [integral_finsetSum _ fun i _ => ((hg i).integrable Q).const_mul (a i)]
  simp only [integral_const_mul]

def vectors (p : Parameters) (n R : ℕ) (G : Fin m → Field → ℝ) : Set (Fin m → ℝ) :=
  (fun η : Pins (cube n R) => fun i => expectation (pinnedField p n (cube n R) η) (G i)) ''
    {η | admissible n (B := cube n R) η}

def AllIntervals (p : Parameters) (P : State) : Prop :=
  ∀ {R : ℕ}, 0 < R → ∀ D : Domain, Metric.ball (0 : Space) (R : ℝ) ⊆ D.val →
  ∀ {g : Inside D.val → ℝ}, Measurable g → ∀ {M : ℝ}, (∀ x, |g x| ≤ M) →
  ∀ {F : Field → ℝ}, ContinuousObservable F →
  Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F → F = g ∘ observe D.val →
  ∀ c δ : ℝ, 0 ≤ δ → (∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
    |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ) → |expectation P F - c| ≤ δ

theorem directions (h : AllIntervals p P)
    (hg : ∀ i, IncreasingCylinder (G i)) :
    ∀ᶠ R in atTop, ∀ a : Fin m → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ x ∈ vectors p n R G,
        (∑ i, a i * expectation P (G i)) ≤ (∑ i, a i * x i) + ε := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr (fun i => supported (hg i)),
    eventually_all.mpr (fun i => cylinder_local (hg i))] with R hR hs hl
  obtain ⟨D,hD⟩ := domain_exists R
  choose g hgm hb heq using fun i => hs i D hD
  choose M hM using hb
  intro a ε he
  have eq : objective G a = objective g a ∘ observe D.val := by
    funext x
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (congrFun (heq i) x)
  have obs := objective_obs hg a
  have env := h hR D hD
    (objective_meas hgm a) (objective_bound hM a) obs (objective_meas hl a) eq
  filter_upwards [one_direction obs env he] with n hn
  obtain ⟨η,ha,hη⟩ := hn
  refine ⟨_,⟨η,ha,rfl⟩,?_⟩
  rwa [objective_integral hg,objective_integral hg] at hη

end Mesh

end QuarticField
end
