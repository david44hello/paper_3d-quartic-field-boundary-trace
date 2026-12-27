-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh

/-- Choose a single strictly increasing mesh index. At each radius ask
for the first finitely many requirements whose inner tails already hold.
There is no assumption of uniformity in the outer radius. -/
theorem select {I : Type} [Countable I] [Nonempty I]
    (T : I → ℕ → ℕ → Prop) (good : ℕ → ℕ → Prop)
    (h : ∀ i, ∀ᶠ R in atTop, ∀ᶠ n in atTop, T i R n)
    (hg : ∀ R, ∀ᶠ n in atTop, good R n) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ R, good R (n R)) ∧
      ∀ i, ∀ᶠ R in atTop, T i R (n R) := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  let B (R j n : ℕ) := (∀ᶠ m in atTop, T (e j) R m) → T (e j) R n
  have hB (R j) : ∀ᶠ n in atTop, B R j n := by
    by_cases ht : ∀ᶠ m in atTop, T (e j) R m
    · exact ht.mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ he => (ht he).elim
  have threshold (R : ℕ) : ∃ m : ℕ, ∀ n ≥ m, good R n ∧
      ∀ j ∈ Finset.range (R+1), B R j n :=
    eventually_atTop.1 ((hg R).and ((eventually_all_finset _).2 (fun j _ => hB R j)))
  choose m hm using threshold
  let n (R : ℕ) := (Finset.range (R+1)).sup m + R
  have hn (R) : m R ≤ n R := (Finset.le_sup (f := m)
    (Finset.mem_range.mpr (Nat.lt_succ_self R))).trans (Nat.le_add_right _ _)
  refine ⟨n, strictMono_nat_of_lt_succ ?_, fun R => (hm R _ (hn R)).1, ?_⟩
  · intro R
    exact Nat.add_lt_add_of_le_of_lt (Finset.sup_mono (Finset.range_mono (by omega))) (by omega)
  intro i
  obtain ⟨j,rfl⟩ := he i
  filter_upwards [eventually_ge_atTop j, h (e j)] with R hR hT
  exact (hm R _ (hn R)).2 j (Finset.mem_range.mpr (by omega)) hT

def tol (i : ℕ) := 1 / ((i : ℝ) + 1)

theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol; positivity

theorem tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Replace a law-dependent mesh threshold by one valid for all laws
for this single test. Only a near maximizer is used. -/
theorem uniform {I : Type} (A : I → ℝ) (B : ℕ → ℕ → ℝ)
    (hb : BddAbove (Set.range A))
    (h : ∀ i ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, A i ≤ B R n + ε)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i, A i ≤ B R n + ε := by
  cases isEmpty_or_nonempty I with
  | inl hi => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ i => isEmptyElim i
  | inr hi =>
    obtain ⟨_,⟨i,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup (Set.range_nonempty A)
      (sub_lt_self (sSup (Set.range A)) (half_pos he))
    filter_upwards [h i _ (half_pos he)] with R hR
    filter_upwards [hR] with n hn
    intro j
    linarith only [hn, hmax, le_csSup hb (Set.mem_range_self j)]

/-- The diagonal selection works simultaneously for every test and
both signs. The comparison is uniform over states at any given accuracy. -/
theorem diagonal {I J : Type} [Countable I] [Nonempty I]
    (A : I → J → ℝ) (B : I → ℕ → ℕ → ℝ) (good : ℕ → ℕ → Prop)
    (hb : ∀ i, BddAbove (Set.range (A i)))
    (h : ∀ i j ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, A i j ≤ B i R n + ε)
    (hg : ∀ R, ∀ᶠ n in atTop, good R n) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ R, good R (n R)) ∧
      ∀ i ε, 0 < ε → ∀ᶠ R in atTop, ∀ j, A i j ≤ B i R (n R) + ε := by
  let T := fun ik : I × ℕ => fun R n => ∀ j, A ik.1 j ≤ B ik.1 R n + tol ik.2
  obtain ⟨n,hn,hg',ht⟩ := select T good
    (fun ik => uniform _ _ (hb _) (h _) (tol_pos ik.2)) hg
  refine ⟨n, hn, hg', ?_⟩
  intro i ε he
  obtain ⟨k,hk⟩ := (tol_zero.eventually (gt_mem_nhds he)).exists
  filter_upwards [ht (i,k)] with R hr
  exact fun j => (hr j).trans (add_le_add le_rfl hk.le)

/-- A scalar sequence converges if every subsequence has a further
subsequence converging to the same value. -/
theorem limit {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun i => f (σ (τ i))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra hn
  obtain ⟨σ,hσ,ha⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ i in atTop, ¬ dist (f i) x < ε from not_eventually.mp hn)
  obtain ⟨τ,_,ht⟩ := h σ hσ
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
  exact ha _ hi

end Mesh

end QuarticField
end
