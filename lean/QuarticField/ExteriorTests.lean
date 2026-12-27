-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace ExteriorTests
variable {W : Set Space}

/-- A collection of bounded, continuous cylinder tests on an open region.
Finite maxima and complements preserve the range [0,1]. -/
inductive Test01 (W : Set Space) : (Field → ℝ) → Prop where
  | zero : Test01 W (fun _ => 0)
  | ramp {n : ℕ} {f : Fin n → Test} (hf : ∀ i, Orthants.Positive W (f i))
      (a : Fin n → ℝ) (k : ℕ) : Test01 W (Ramp.cylinder f a k)
  | compl {f} (h : Test01 W f) : Test01 W (fun X => 1 - f X)
  | sup {f g} (hf : Test01 W f) (hg : Test01 W g) : Test01 W (fun X => max (f X) (g X))

theorem Test01.basic {f : Field → ℝ} (h : Test01 W f) :
    Measurable f ∧ ∀ X, f X ∈ Icc (0:ℝ) 1 := by
  induction h with
  | zero => exact ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
  | ramp hf a k =>
    exact ⟨PinOrder.meas (Ramp.admissible_cylinder (fun i => (hf i).2) a k),
      fun _ => Ramp.bounds _ _ _ _⟩
  | compl h ih =>
    refine ⟨measurable_const.sub ih.1, ?_⟩
    intro X
    exact ⟨sub_nonneg.mpr (ih.2 X).2, sub_le_self _ (ih.2 X).1⟩
  | sup hf hg ih ig => exact ⟨ih.1.max ig.1, fun X =>
      ⟨(ih.2 X).1.trans (le_max_left _ _), max_le (ih.2 X).2 (ig.2 X).2⟩⟩

theorem Test01.limit {f : Field → ℝ} (h : Test01 W f)
    {X : ℕ → Field} {Y : Field} (hx : ∀ n, LocallyHMinus3 (X n)) (hy : LocallyHMinus3 Y)
    (hl : LocalConvergence X Y) : Tendsto (fun n => f (X n)) atTop (𝓝 (f Y)) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | ramp hf a k =>
    exact (Ramp.admissible_cylinder (fun i => (hf i).2) a k).observable.2.2 X Y hx hy hl
  | compl h ih => exact tendsto_const_nhds.sub ih
  | sup hf hg ih ig => exact ih.max ig

/-- Pointwise sequential closure, iterated as needed. -/
inductive Closed01 (W : Set Space) : (Field → ℝ) → Prop where
  | test {f} (h : Test01 W f) : Closed01 W f
  | seq {f : ℕ → Field → ℝ} {g : Field → ℝ} (h : ∀ i, Closed01 W (f i))
      (lim : ∀ X, Tendsto (fun i => f i X) atTop (𝓝 (g X))) : Closed01 W g

theorem Closed01.basic {f : Field → ℝ} (h : Closed01 W f) :
    Measurable f ∧ ∀ X, f X ∈ Icc (0:ℝ) 1 := by
  induction h with
  | test ht => exact ht.basic
  | seq h lim ih =>
    exact ⟨measurable_of_tendsto_metrizable (fun i => (ih i).1) (tendsto_pi_nhds.mpr lim),
      fun X => isClosed_Icc.mem_of_tendsto (lim X) (Eventually.of_forall fun i => (ih i).2 X)⟩

theorem Closed01.compl {f} (h : Closed01 W f) : Closed01 W (fun X => 1 - f X) := by
  induction h with
  | test ht => exact .test ht.compl
  | seq h lim ih => exact .seq ih fun X => tendsto_const_nhds.sub (lim X)

theorem Closed01.sup {f g} (h : Closed01 W f) (k : Closed01 W g) :
    Closed01 W (fun X => max (f X) (g X)) := by
  induction h with
  | test ht =>
    induction k with
    | test kt => exact .test (ht.sup kt)
    | seq h lim ih => exact .seq ih fun X => tendsto_const_nhds.max (lim X)
  | seq h lim ih => exact .seq ih fun X => (lim X).max tendsto_const_nhds

def Good (W : Set Space) (A : Set Field) := Closed01 W (A.indicator (fun _ => 1))

theorem empty (W : Set Space) : Good W ∅ := by
  simpa [Good] using (Closed01.test (Test01.zero (W := W)))

theorem union {A B : Set Field} (ha : Good W A) (hb : Good W B) : Good W (A ∪ B) := by
  have he : (A ∪ B).indicator (fun _ => (1:ℝ)) =
      fun X => max (A.indicator (fun _ => (1:ℝ)) X) (B.indicator (fun _ => (1:ℝ)) X) := by
    ext X
    by_cases h : X ∈ A <;> by_cases k : X ∈ B <;> simp [h,k]
  unfold Good at *
  rw [he]
  exact ha.sup hb

theorem good_iUnion (A : ℕ → Set Field) (h : ∀ i, Good W (A i)) : Good W (⋃ i, A i) := by
  let S := fun n => ⋃ i < n, A i
  have hg (n : ℕ) : Good W (S n) := by
    induction n with
    | zero => simpa [S] using empty W
    | succ n ih =>
      have eq : S (n+1) = S n ∪ A n := by
        ext X
        simp only [S, mem_iUnion, exists_prop, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq,
          or_and_right, exists_or, exists_eq_left]
      rw [eq]
      exact union ih (h n)
  refine Closed01.seq (f := fun n => (S n).indicator (fun _ => (1:ℝ))) hg fun X => ?_
  apply tendsto_const_nhds.congr'
  by_cases hx : X ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_gt_atTop i] with n hn
    have hs : X ∈ S n := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hn,hi⟩⟩
    simp [hx,hs]
  · refine Eventually.of_forall fun n => ?_
    have hs : X ∉ S n := by
      intro hs
      obtain ⟨i,hi⟩ := mem_iUnion.mp hs
      exact hx (mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).choose_spec⟩)
    simp [hx,hs]

theorem generated {A : Set Field} (ha : MeasurableSet[Orthants.sigma W] A) : Good W A := by
  refine MeasurableSpace.induction_on_inter (m := Orthants.sigma W)
    (C := fun B _ => Good W B) rfl (Orthants.piSystem W) (empty _) ?_ ?_
    (fun f _ _ h => good_iUnion f h) A ha
  · rintro E ⟨n, f, a, hf, rfl⟩
    exact Closed01.seq (fun k => .test (.ramp hf a k)) fun X =>
      tendsto_const_nhds.congr' (EventuallyEq.symm (Ramp.eventually_indicator f a X))
  · intro E _ h
    have he : Eᶜ.indicator (fun _ => (1:ℝ)) =
        fun X => 1 - E.indicator (fun _ => (1:ℝ)) X := by
      ext X; by_cases hx : X ∈ E <;> simp [hx]
    unfold Good at *
    rw [he]
    exact h.compl

theorem test_tendsto {μ : Measure Field} {f : Field → ℝ} (hf : Integrable f μ)
    {h : ℕ → Field → ℝ} {g : Field → ℝ} (ht : ∀ i, Closed01 W (h i))
    (hl : ∀ X, Tendsto (fun i => h i X) atTop (𝓝 (g X))) :
    Tendsto (fun i => ∫ X, f X*h i X ∂μ) atTop (𝓝 (∫ X, f X*g X ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun X => ‖f X‖)
    (fun i => hf.aestronglyMeasurable.mul (ht i).basic.1.aestronglyMeasurable)
    hf.norm (fun i => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => (hl X).const_mul _)
  have hm := (ht i).basic.2 X
  rw [norm_mul, Real.norm_eq_abs (h i X), abs_of_nonneg hm.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hm.2

theorem extend {μ : Measure Field} {f g u : Field → ℝ} {ε : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ H, Test01 W H → (∫ X, f X*H X ∂μ) ≤ (∫ X, g X*H X ∂μ) + ε)
    (hu : Closed01 W u) : (∫ X, f X*u X ∂μ) ≤ (∫ X, g X*u X ∂μ) + ε := by
  induction hu with
  | test ht => exact h _ ht
  | seq hs lim ih =>
    exact le_of_tendsto_of_tendsto' (test_tendsto hf hs lim)
      ((test_tendsto hg hs lim).add_const _) ih

theorem events {P : State} (hp : FieldLaw P) (hw : IsOpen W) {f g : Field → ℝ} {ε : ℝ}
    (hf : Integrable f P.toMeasure) (hg : Integrable g P.toMeasure)
    (h : ∀ H, Test01 W H →
      (∫ X, f X*H X ∂P.toMeasure) ≤ (∫ X, g X*H X ∂P.toMeasure) + ε)
    (A : Set Field) (ha : MeasurableSet[regionSigma W] A) :
    (∫ X in A, f X ∂P.toMeasure) ≤ (∫ X in A, g X ∂P.toMeasure) + ε := by
  obtain ⟨E,he,heq⟩ := Orthants.determines_event (Orthants.split_of_open hw) ha
  have ht := extend hf hg h (generated he)
  have eq (v : Field → ℝ) :
      (∫ X, v X * E.indicator (fun _ => (1:ℝ)) X ∂P.toMeasure) =
        (∫ X in A, v X ∂P.toMeasure) := by
    rw [Measure.restrict_congr_set (heq P hp), ← integral_indicator (Orthants.sigma_le W E he)]
    exact integral_congr_ae (ae_of_all _ fun X => by by_cases hx : X ∈ E <;> simp [hx])
  rwa [eq, eq] at ht

end ExteriorTests

end QuarticField
end
