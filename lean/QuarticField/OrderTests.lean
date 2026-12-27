-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit
public import QuarticField.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace OrderTests
open TopologicalSpace
open scoped ContDiff
variable {n r M : ℕ}

structure Data (n r M : ℕ) where
  f : Fin n → Test
  supported : ∀ i, f i ∈ regionTests (Metric.closedBall 0 (r : ℝ))
  positive : ∀ i x, 0 ≤ f i x
  g : C((Fin n → ℝ), ℝ)
  smooth : ContDiff ℝ ∞ g
  mono : Monotone g
  bound : ∀ y, |g y| ≤ M ∧ ‖fderiv ℝ g y‖ ≤ M

def Data.apply (p : Data n r M) : Field → ℝ := fun X => p.g (fun i => X (p.f i))

theorem Data.increasing (p : Data n r M) : IncreasingCylinder p.apply :=
  ⟨n, p.f, p.g, p.positive, p.mono, p.smooth, ⟨M,p.bound⟩, rfl⟩

theorem represent {F : Field → ℝ} (hf : IncreasingCylinder F) :
    ∃ (n r M : ℕ) (p : Data n r M), p.apply = F := by
  obtain ⟨n,f,g,hf,hm,hs,⟨C,hC⟩,rfl⟩ := hf
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have h (i : Fin n) : ∃ r : ℕ, f i ∈ regionTests (Metric.closedBall 0 (r:ℝ)) :=
    Coordinates.eventually_supported f i
  choose R hR using h
  let r := Finset.univ.sup R
  have hr (i : Fin n) : f i ∈ regionTests (Metric.closedBall 0 (r:ℝ)) := by
    have he : R i ≤ r := Finset.le_sup (Finset.mem_univ i)
    exact Set.Subset.trans (hR i) (Metric.closedBall_subset_closedBall (by exact_mod_cast he))
  exact ⟨n,r,M,⟨f,hr,hf,⟨g, hs.continuous⟩,hs,hm,fun y =>
    ⟨(hC y).1.trans hM.le, (hC y).2.trans hM.le⟩⟩,rfl⟩

def Data.code (p : Data n r M) : (Fin n → Jet) × C((Fin n → ℝ), ℝ) :=
  (fun i => jet (p.f i), p.g)

theorem Data.pointwise {p : ℕ → Data n r M} {q : Data n r M}
    (h : Tendsto (fun j => (p j).code) atTop (𝓝 q.code)) (X : SobolevField) :
    Tendsto (fun j => (p j).apply X.val) atTop (𝓝 (q.apply X.val)) := by
  have hg : Tendsto (fun j => (p j).g) atTop (𝓝 q.g) := (continuous_snd.tendsto _).comp h
  have hf : Tendsto (fun j i => jet ((p j).f i)) atTop (𝓝 (fun i => jet (q.f i))) :=
    (continuous_fst.tendsto _).comp h
  apply hg.eval
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨C,_,hC⟩ := X.property.2.2 _ (isCompact_closedBall (0 : Space) (r:ℝ))
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp hf i)).const_mul C
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun j => ?_
  rw [Real.dist_eq]
  exact hC _ ((p j).supported i) _ (q.supported i)

theorem Data.integrals {p : ℕ → Data n r M} {q : Data n r M}
    (h : Tendsto (fun j => (p j).code) atTop (𝓝 q.code))
    {P : State} (hp : FieldLaw P) :
    Tendsto (fun j => expectation P (p j).apply) atTop (𝓝 (expectation P q.apply)) := by
  obtain ⟨ν,hν⟩ := hp
  have he (u : Data n r M) := FieldLaw.integrate hν (PinOrder.meas u.increasing)
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (M:ℝ)) (fun j =>
    ((PinOrder.meas (p j).increasing).comp measurable_subtypeVal).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun X => ?_)
    (ae_of_all _ fun X => Data.pointwise h X)
  rw [Real.norm_eq_abs]
  exact ((p j).bound _).1

/-- Countably many cylinders suffice to detect the order. Approximation
is inside the original class with the support and uniform bound fixed. -/
theorem test_family :
    ∃ F : ℕ → Field → ℝ, (∀ j, IncreasingCylinder (F j)) ∧
    ∀ P Q : State, FieldLaw P → FieldLaw Q →
      (∀ j, expectation P (F j) ≤ expectation Q (F j)) → Below P Q := by
  have hdata (n r M : ℕ) : ∃ d : ℕ → Data n r M, ∀ q : Data n r M, ∃ b : ℕ → ℕ,
      Tendsto (fun j => (d (b j)).code) atTop (𝓝 q.code) := by
    have := Coordinates.secondCountable_jet
    let S := Set.range (Data.code (n := n) (r := r) (M := M))
    let z : Data n r M := ⟨fun _ => 0, by simp [regionTests], by simp,
      0, contDiff_const, monotone_const, by simp⟩
    have : Nonempty S := ⟨⟨z.code, Set.mem_range_self z⟩⟩
    obtain ⟨a,ha⟩ := exists_dense_seq S
    choose d hd using fun j => (a j).property
    refine ⟨d, fun q => ?_⟩
    let u : S := ⟨q.code, Set.mem_range_self q⟩
    obtain ⟨t,ht,hu⟩ := mem_closure_iff_seq_limit.mp (ha u)
    choose b hb using ht
    refine ⟨b, ?_⟩
    simp_rw [hd, hb]
    exact (continuous_subtypeVal.tendsto u).comp hu
  choose d hd using hdata
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  let A := fun a : ℕ × ℕ × ℕ × ℕ => (d a.1 a.2.1 a.2.2.1 a.2.2.2).apply
  refine ⟨A ∘ e, fun j => Data.increasing _, ?_⟩
  intro P Q hp hq h
  apply Below.iff_expectation.mpr
  intro F hf
  obtain ⟨n,r,M,q,rfl⟩ := represent hf
  obtain ⟨b,hb⟩ := hd n r M q
  refine le_of_tendsto_of_tendsto' (Data.integrals hb hp) (Data.integrals hb hq) fun j => ?_
  obtain ⟨k,hk⟩ := he (n,r,M,b j)
  have h' := h k
  rw [Function.comp_apply, hk] at h'
  exact h'

end OrderTests

end QuarticField
end
