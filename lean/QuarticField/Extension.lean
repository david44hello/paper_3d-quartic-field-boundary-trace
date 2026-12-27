-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Orthants
public import QuarticField.Separation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped MeasureTheory

namespace Tests

variable {Ω : Type*} (m t : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

def Agrees (f : Ω → ℝ) : Prop := μ[f | m] =ᵐ[μ] μ[f | t]

def Good (A : Set Ω) := Agrees m t μ (A.indicator fun _ => 1)

variable {μ m t}
theorem limit {fs : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hm : m ≤ m₀)
    (ht : t ≤ m₀)
    (hi : ∀ n, Integrable (fs n) μ) (hb : ∀ n x, |fs n x| ≤ 1)
    (hl : ∀ x, Tendsto (fun n => fs n x) atTop (𝓝 (f x)))
    (h : ∀ n, Agrees m t μ (fs n)) :
    Agrees m t μ f := by
  have bound (n) : ∀ᵐ x ∂μ, ‖fs n x‖ ≤ 1 := ae_of_all _ fun x => by simpa using hb n x
  have heq (n) : condExpL1 hm μ (fs n) = condExpL1 ht μ (fs n) := by
    rw [Lp.ext_iff]
    exact (condExp_ae_eq_condExpL1 hm _).symm.trans
      ((h n).trans (condExp_ae_eq_condExpL1 ht _))
  have e := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_condExpL1_of_dominated_convergence hm (fun _ => (1:ℝ)) (fun n => (hi n).1)
      (integrable_const _) bound (ae_of_all _ hl))
    (tendsto_condExpL1_of_dominated_convergence ht (fun _ => (1:ℝ)) (fun n => (hi n).1)
      (integrable_const _) bound (ae_of_all _ hl))
    (Eventually.of_forall heq)
  exact (condExp_ae_eq_condExpL1 hm _).trans (by rw [e]; exact (condExp_ae_eq_condExpL1 ht _).symm)

omit [IsFiniteMeasure μ] in
theorem good_empty : Good m t μ ∅ := by
  simp [Good, Agrees]

theorem good_compl {A : Set Ω} (hm : m ≤ m₀)
    (ht : t ≤ m₀)
    (ha : MeasurableSet A) (h : Good m t μ A) : Good m t μ Aᶜ := by
  have heq : Aᶜ.indicator (fun _ => (1:ℝ)) =
      (fun _ => (1:ℝ)) - A.indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  unfold Good Agrees at *
  rw [heq]
  have hi : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  refine (condExp_sub hi (hi.indicator ha) m).trans (EventuallyEq.trans ?_
    (condExp_sub hi (hi.indicator ha) t).symm)
  rw [condExp_const hm, condExp_const ht]
  exact EventuallyEq.rfl.sub h

theorem good_union {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) (u : Good m t μ A) (v : Good m t μ B) : Good m t μ (A ∪ B) := by
  have heq : (A ∪ B).indicator (fun _ => (1:ℝ)) =
      A.indicator (fun _ => (1:ℝ)) + B.indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, show x ∉ B from fun h => disjoint_left.mp hd hx h]
    · by_cases hy : x ∈ B <;> simp [hx, hy]
  unfold Good Agrees at *
  rw [heq]
  have hi : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  exact (condExp_add (hi.indicator ha) (hi.indicator hb) m).trans
    ((u.add v).trans (condExp_add (hi.indicator ha) (hi.indicator hb) t).symm)

theorem good_iUnion (hm : m ≤ m₀)
    (ht : t ≤ m₀)
    (A : ℕ → Set Ω) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ i, MeasurableSet (A i)) (h : ∀ i, Good m t μ (A i)) :
    Good m t μ (⋃ i, A i) := by
  let E (n : ℕ) := ⋃ i < n, A i
  have em (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ha i
  have eg (n : ℕ) : Good m t μ (E n) := by
    induction n with
    | zero => simpa [E] using (good_empty (μ := μ) (m := m) (t := t))
    | succ n ih =>
      have e : E (n+1) = E n ∪ A n := by
        ext x
        simp only [E, mem_iUnion, exists_prop, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq,
          or_and_right, exists_or, exists_eq_left]
      have disj : Disjoint (E n) (A n) :=
        disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun hi => hd (ne_of_lt hi)
      rw [e]
      exact good_union (em n) (ha n) disj ih (h n)
  refine limit (fs := fun n => (E n).indicator fun _ => (1:ℝ)) hm ht
    (fun n => (integrable_const _).indicator (em n)) ?_ ?_ eg
  · intro n x
    by_cases hx : x ∈ E n <;> simp [hx]
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_gt_atTop i] with n hn
    have hx' : x ∈ E n := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hn,hi⟩⟩
    simp [hx, hx']
  · apply Eventually.of_forall
    intro n
    have hx' : x ∉ E n := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨_, hxi⟩ := mem_iUnion.mp hi
      exact hx (mem_iUnion.mpr ⟨i, hxi⟩)
    simp [hx, hx']

variable {P : State} {D : Set Space} {γ : TraceMap}

def RampAgreement (P : State) (D : Set Space) (γ : TraceMap) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Test) (a : Fin n → ℝ), (∀ i, Orthants.Positive D (f i)) →
  ∀ k : ℕ, Agrees (regionSigma (exterior D)) (traceSigma γ) P.toMeasure (Ramp.cylinder f a k)

theorem for_orthant (ht : Measurable γ) (h : RampAgreement P D γ)
    {A : Set Field} (ha : A ∈ Orthants.events D) :
    Good (regionSigma (exterior D)) (traceSigma γ) P.toMeasure A := by
  obtain ⟨n, f, a, hf, rfl⟩ := ha
  have hi k := (Ramp.admissible_cylinder (fun i => (hf i).2) a k).integrable P
  refine limit (regionSigma_le _) ht.comap_le hi ?_ ?_ (h n f a hf)
  · intro k X
    have hb := Ramp.bounds a k Finset.univ (fun i => X (f i))
    exact (abs_of_nonneg hb.1).le.trans hb.2
  · exact fun X => tendsto_const_nhds.congr' (EventuallyEq.symm (Ramp.eventually_indicator f a X))

theorem for_generated (ht : Measurable γ) (h : RampAgreement P D γ)
    {A : Set Field} (ha : MeasurableSet[Orthants.sigma D] A) :
    Good (regionSigma (exterior D)) (traceSigma γ) P.toMeasure A := by
  refine MeasurableSpace.induction_on_inter (m := Orthants.sigma D)
    (C := fun B _ => Good (regionSigma (exterior D)) (traceSigma γ) P.toMeasure B)
    rfl (Orthants.piSystem D) good_empty (fun _ hb => for_orthant ht h hb)
    ?_ ?_ A ha
  · exact fun B hb hB => good_compl (regionSigma_le _) ht.comap_le (Orthants.sigma_le D B hb) hB
  · exact fun f hd hf ih => good_iUnion (regionSigma_le _) ht.comap_le f hd
      (fun i => Orthants.sigma_le D _ (hf i)) ih

theorem from_ramps (hp : FieldLaw P) (ho : IsOpen D) (hm : Measurable γ)
    (he : ReadFrom P (exterior D) γ) (h : RampAgreement P D γ) : Separated P D γ := by
  apply separated_of_indicators hm he
  intro A ha
  obtain ⟨E, hE, eq⟩ := Orthants.determines_event (Orthants.split_of_open ho) ha
  have hi := Squeeze.indicator_const_ae_eq_of_ae_eq (eq P hp) (1:ℝ)
  exact (condExp_congr_ae hi).trans ((for_generated hm h hE).trans
    (condExp_congr_ae hi.symm))

/-- Last step of the unbounded-domain argument. It suffices to construct
the one-sided predictors for smooth increasing cylinders supported inside
the domain. The side of comparison can depend on the state. -/
theorem from_predictors (hp : FieldLaw P) (ho : IsOpen D) (hm : Measurable γ)
    (he : ReadFrom P (exterior D) γ)
    (predict : ∀ F, IncreasingCylinder F → Measurable[regionSigma D] F → OneSided P D γ F) :
    Separated P D γ := by
  apply from_ramps hp ho hm he
  intro n f a hf k
  have hF := Ramp.admissible_cylinder (fun i => (hf i).2) a k
  have hmF : Measurable[regionSigma D] (Ramp.cylinder f a k) := by
    have hobs : Measurable[regionSigma D] (observe D) := Measurable.of_comap_le le_rfl
    have hξ : Measurable (fun Y : Inside D => fun i => Y ⟨f i, (hf i).1⟩) :=
      Measurable.of_eval fun i => measurable_pi_apply (⟨f i, (hf i).1⟩ : ↥(regionTests D))
    exact (Ramp.smooth a k Finset.univ).continuous.measurable.comp (hξ.comp hobs)
  exact (predict _ hF hmF).identify (hF.integrable P) hm he

end Tests

end QuarticField
end
