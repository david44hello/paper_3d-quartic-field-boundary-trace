-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.InteriorCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open LatticeGibbs.Quartic Split Buffered

theorem pair_transfer {a b c d A B C D M : ℝ} (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hC : 1/2*C ≤ c) (hD : 1/2*D ≤ d)
    (h : A*B ≤ M*(C*D)) : a*b ≤ 4*M*(c*d) := by
  have h1 := mul_le_mul hA hB hb (ha.trans hA)
  have h2 := mul_le_mul hC hD (by positivity) ((by positivity : 0 ≤ 1/2*C).trans hC)
  linarith only [h1,h,mul_le_mul_of_nonneg_left h2 hM]

theorem integrate_pair {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hs : MeasurableSet S) {a b c d : X → ℝ} {M : ℝ}
    (ha : Integrable a (μ.restrict S)) (hb : Integrable b (μ.restrict S))
    (hc : Integrable c (μ.restrict S)) (hd : Integrable d (μ.restrict S))
    (h : ∀ x ∈ S, ∀ y ∈ S, a x * b y ≤ M * (c x * d y)) :
    (∫ x in S, a x ∂μ) * (∫ y in S, b y ∂μ) ≤
      M * ((∫ x in S, c x ∂μ) * (∫ y in S, d y ∂μ)) := by
  have hp (y) (hy : y ∈ S) :
      (∫ x in S, a x ∂μ) * b y ≤ M * ((∫ x in S, c x ∂μ) * d y) := by
    rw [← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
    exact setIntegral_mono_on (ha.mul_const _) ((hc.mul_const _).const_mul _) hs
      (fun x hx => h x hx y hy)
  rw [← integral_const_mul (∫ x in S, a x ∂μ),
    ← integral_const_mul (∫ x in S, c x ∂μ), ← integral_const_mul M]
  exact setIntegral_mono_on (hb.const_mul _) ((hd.const_mul _).const_mul _) hs hp

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
variable {n : ℕ} {J : I → I → ℝ}

theorem local_nonneg (J : I → I → ℝ) (h r l : I → ℝ) (a : ℝ) (y : Out A → ℝ) :
    0 ≤ localZ A J h r l a y :=
  integral_nonneg fun _ => (weight_pos _ _ _ _ _).le

/-- Apply the uncut comparison in the small cube to four choices of
the source. On the exterior, the first and third sources coincide, as
do the second and fourth. The cost depends on the inner cube only. -/
theorem one_piece (p : Parameters) {c M : ℝ} (hM : 0 ≤ M)
    (cost : ∀ (V : Type) [Fintype V] (W : Window n V), Cut.Cost (W.full p) (mesh n) c)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hd : ∀ i, ∑ j, J i j ≤ 6*mesh n)
    (hs : 2 * (Fintype.card (In A) : ℝ) * Real.exp (-c / Real.sqrt (mesh n)) ≤ 1/2)
    {u v w z : I → ℝ}
    (hu : Cut.FieldCap J u (mesh n)) (hv : Cut.FieldCap J v (mesh n))
    (hw : Cut.FieldCap J w (mesh n)) (hz : Cut.FieldCap J z (mesh n))
    (he : right A u = right A w) (he' : right A v = right A z)
    (h : ∀ x ∈ rangeSet (Out A) (mesh n), ∀ y ∈ rangeSet (Out A) (mesh n),
      let Z := fun f => insideZ A J f (quad p n I) (quartic p n I)
      Z u x * Z v y ≤ M * (Z w x * Z z y)) :
    let Z := fun f => cutZ J f (quad p n I) (quartic p n I) (mesh n)
    Z u * Z v ≤ 4*M*(Z w * Z z) := by
  let r := quad p n I
  let l := quartic p n I
  let a := mesh n
  have hl : ∀ i, 0 < l i := qpos p n
  have hi (t) := decomposition A t r l a sym hl
  change cutZ J u r l a * cutZ J v r l a ≤ 4*M*(cutZ J w r l a * cutZ J z r l a)
  rw [(hi u).1, (hi v).1, (hi w).1, (hi z).1]
  refine integrate_pair (range_meas _ _) (hi u).2 (hi v).2 (hi w).2 (hi z).2 ?_
  intro x hx y hy
  have ht (t) (cap : Cut.FieldCap J t (mesh n)) (q) (hq : q ∈ rangeSet (Out A) (mesh n)) :=
    inside_compare A p cost sym nn hd cap hs hq
  have pos (t) (q) : 0 ≤ insideZ A J t r l q :=
    (partitionFn_pos _ _ _ (left A l) (fun i => hl i.val)).le
  have hlocal := pair_transfer hM (local_nonneg A J u r l a x)
    (local_nonneg A J v r l a y) (ht u hu x hx).2 (ht v hv y hy).2
    (pos w x) (pos z y) (ht w hw x hx).1 (ht z hz y hy).1 (h x hx y hy)
  have e1 : outside A J u r l x = outside A J w r l x := by unfold outside; rw [he]
  have e2 : outside A J v r l y = outside A J z r l y := by unfold outside; rw [he']
  have hpos : 0 ≤ outside A J w r l x * outside A J z r l y :=
    (mul_pos (weight_pos _ _ _ _ _) (weight_pos _ _ _ _ _)).le
  unfold fibre
  rw [e1,e2]
  change localZ A J u r l a x * _ * (localZ A J v r l a y * _) ≤
    4*M*(localZ A J w r l a x * _ * (localZ A J z r l a y * _))
  linarith only [mul_le_mul_of_nonneg_right hlocal hpos]

end Comparison

end QuarticField
end
