-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.EndpointInput

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open PinOrder
variable {p : Parameters} {K : Specification}

/-- The endpoint property with one chosen sign. -/
def EndLaw (p : Parameters) (K : Specification) (b : Bool) (Q : State) : Prop :=
  DLR p K Q ∧ ∀ P, DLR p K P → if b then Below P Q else Below Q P

theorem EndLaw.unique {b : Bool} {P Q : State} (hp : EndLaw p K b P)
    (hq : EndLaw p K b Q) : P = Q := by
  have h := hp.2 _ hq.1
  have g := hq.2 _ hp.1
  cases b
  · exact Orthants.antisymm hp.1.1.1 hq.1.1.1 h g
  · exact Orthants.antisymm hp.1.1.1 hq.1.1.1 g h

theorem EndLaw.comp {b : Bool} {P Q : State} (h : EndLaw p K b Q) (hp : DLR p K P)
    {F : Field → ℝ} (hf : IncreasingCylinder F) : value b P F ≤ value b Q F := by
  have hv := h.2 P hp
  cases b
  · exact neg_le_neg (Below.iff_expectation.mp hv F hf)
  · exact Below.iff_expectation.mp hv F hf

/-- On any mesh picked by the diagonal selection, every cluster law
bounds all states on the countable family. -/
theorem cluster_order {F : ℕ → Field → ℝ} (hf : ∀ i, IncreasingCylinder (F i))
    (tests : ∀ P Q : State, FieldLaw P → FieldLaw Q →
      (∀ i, expectation P (F i) ≤ expectation Q (F i)) → Below P Q)
    {n : ℕ → ℕ} {b : Bool}
    (h : ∀ i ε, 0 < ε → ∀ᶠ R in atTop, ∀ P : {P // DLR p K P},
      value b P.val (F i) ≤ value b (fixedBox p (n R) R b) (F i) + ε)
    {σ : ℕ → ℕ} (hs : StrictMono σ) {Q : State} (hq : DLR p K Q)
    (hw : LocalWeak (fun j => fixedBox p (n (σ j)) (σ j) b) Q) : EndLaw p K b Q := by
  refine ⟨hq, ?_⟩
  intro P hp
  have hv (i) : value b P (F i) ≤ value b Q (F i) := by
    by_contra! ht
    obtain ⟨ε, he, he'⟩ := exists_between (sub_pos.mpr ht)
    have hem := hs.tendsto_atTop.eventually (h i ε he)
    have ha := (value_limit hw b (hf i)).eventually
      (gt_mem_nhds (show value b Q (F i) < value b P (F i) - ε by linarith))
    obtain ⟨j,hj,hj'⟩ := (hem.and ha).exists
    exact (not_le_of_gt (show value b (fixedBox p (n (σ j)) (σ j) b) (F i) + ε <
      value b P (F i) from lt_sub_iff_add_lt.mp hj')) (hj ⟨P,hp⟩)
  cases b
  · exact tests Q P hq.1.1 hp.1.1 (fun i => neg_le_neg_iff.mp (hv i))
  · exact tests P Q hp.1.1 hq.1.1 hv

/-- Uniqueness of the extreme limit upgrades subsequential tightness
to full local convergence on the chosen mesh. -/
theorem full_limit {b : Bool} {n : ℕ → ℕ} (hn : StrictMono n)
    (tight : Clusters p K)
    (ext : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Q, DLR p K Q →
      LocalWeak (fun j => fixedBox p (n (σ j)) (σ j) b) Q → EndLaw p K b Q) :
    ∃ Q, EndLaw p K b Q ∧ LocalWeak (fun j => fixedBox p (n j) j b) Q := by
  obtain ⟨Q,hq,σ,hσ,hw⟩ := tight n id hn.tendsto_atTop tendsto_id b
  have hQ := ext σ hσ Q hq hw
  refine ⟨Q,hQ,hq.1.1,fun j => Evaluation.box_law _ _ _,?_⟩
  intro F hf
  apply limit
  intro r hr
  obtain ⟨P,hp,τ,hτ,hp'⟩ := tight (n ∘ r) r (hn.comp hr).tendsto_atTop hr.tendsto_atTop b
  have heq := (ext (r ∘ τ) (hr.comp hτ) P hp hp').unique hQ
  subst P
  exact ⟨τ, hτ, hp'.2.2 F hf⟩

theorem selected (spin : Inputs.SpinInequalities) (approx : InteriorApprox p K)
    (tight : Clusters p K) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ b : Bool, ∃ Q, EndLaw p K b Q ∧
      LocalWeak (fun j => fixedBox p (n j) j b) Q ∧ LocalWeak (fun j => boxes p (n j) j b) Q := by
  obtain ⟨F,hf,ht⟩ := OrderTests.test_family
  let A := fun (i : ℕ × Bool) (P : {P // DLR p K P}) => value i.2 P.val (F i.1)
  let B := fun (i : ℕ × Bool) R n => value i.2 (fixedBox p n R i.2) (F i.1)
  let G := fun R n => ∀ b, cost p n R b < tol R
  have hb (i : ℕ × Bool) : BddAbove (Set.range (A i)) := by
    obtain ⟨M,hM⟩ := bounded (hf i.1)
    exact ⟨M, by rintro _ ⟨P,rfl⟩; exact (abs_le.mp (hM i.2 P.val)).2⟩
  obtain ⟨n,hn,hg,h⟩ := diagonal A B G hb
    (fun i P _ he => approx.upper P.property (hf i.1) i.2 he)
    (fun R => cost_small p spin R _ (tol_pos R))
  refine ⟨n,hn,fun b => ?_⟩
  obtain ⟨Q,hQ,hw⟩ := full_limit (b := b) hn tight
    (fun _ hσ _ hq hw => cluster_order hf ht (fun i => h (i,b)) hσ hq hw)
  refine ⟨Q,hQ,hw,cut_limit hw ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_zero
    (fun _ => cost_nn _ _ _ _) (fun i => (hg i b).le)

theorem endpoints (spin : Inputs.SpinInequalities) (approx : InteriorApprox p K)
    (tight : Clusters p K) : ∃ lo hi, Endpoints p K lo hi := by
  obtain ⟨_,_,h⟩ := selected spin approx tight
  obtain ⟨lo,hl,_⟩ := h false
  obtain ⟨hi,hh,_⟩ := h true
  exact ⟨lo,hi,hl.1,hh.1,fun P hp => ⟨hl.2 P hp, hh.2 P hp⟩⟩

end Mesh

end QuarticField
end
