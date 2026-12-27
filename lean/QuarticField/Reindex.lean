-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.RestrictedKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Reindex
open LatticeGibbs.Quartic
variable {I V : Type} [Fintype I] [Fintype V]

/-- An equivalence on sites transports the product volume and every
Gibbs expectation, including for different site types. -/
theorem integral (e : I ≃ V) {J : I → I → ℝ} {K : V → V → ℝ}
    {h r l : I → ℝ} {g s m : V → ℝ}
    (hb : ∀ i j, K (e i) (e j) = J i j) (hh : ∀ i, g (e i) = h i)
    (hr : ∀ i, s (e i) = r i) (hl : ∀ i, m (e i) = l i) (hp : ∀ i, 0 < l i)
    (F : (V → ℝ) → ℝ) :
    (∫ y, F y ∂gibbsMeasure K g s m) =
      ∫ x, F (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) ∂gibbsMeasure J h r l := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ht (x : I → ℝ) (i) : T x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  have hw (x) : weight K g s m (T x) = weight J h r l x := by
    unfold weight logWeight
    rw [← e.sum_comp (fun v => g v * T x v - s v / 2 * T x v ^ 2 - m v * T x v ^ 4),
      ← e.sum_comp (fun v => ∑ w, K v w * T x v * T x w)]
    simp only [hh,hr,hl,ht]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun w => K (e i) w * x i * T x w)]
    simp only [hb,ht]
  have hm : ∀ v, 0 < m v := by
    intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    rw [hl]; exact hp i
  rw [integral_gibbsMeasure _ _ _ _ hm, integral_gibbsMeasure _ _ _ _ hp]
  unfold gibbsMean partitionFn
  rw [← hT.integral_comp' (fun y => weight K g s m y * F y),
    ← hT.integral_comp' (weight K g s m)]
  simp only [hw]
  rfl

theorem cut (e : I ≃ V) {J : I → I → ℝ} {K : V → V → ℝ}
    {h r l : I → ℝ} {g s m : V → ℝ}
    (hb : ∀ i j, K (e i) (e j) = J i j) (hh : ∀ i, g (e i) = h i)
    (hr : ∀ i, s (e i) = r i) (hl : ∀ i, m (e i) = l i) (hp : ∀ i, 0 < l i)
    {S : Set (I → ℝ)} {U : Set (V → ℝ)} (hs : MeasurableSet S) (hu : MeasurableSet U)
    (hc : ∀ x, MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x ∈ U ↔ x ∈ S)
    {F : (V → ℝ) → ℝ} {G : (I → ℝ) → ℝ}
    (he : ∀ x, F (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = G x) :
    (∫ y, F y ∂Split.normalized (gibbsMeasure K g s m) U) =
      ∫ x, G x ∂Split.normalized (gibbsMeasure J h r l) S := by
  have aux {P : (V → ℝ) → ℝ} {Q : (I → ℝ) → ℝ}
      (eq : ∀ x, P (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = Q x) :
      (∫ y in U, P y ∂gibbsMeasure K g s m) = ∫ x in S, Q x ∂gibbsMeasure J h r l := by
    rw [← integral_indicator hu, ← integral_indicator hs, integral e hb hh hr hl hp]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Set.indicator, hc, eq])
  have hm := aux (P := fun _ => 1) (Q := fun _ => 1) (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hm
  rw [Split.normalized_integral, Split.normalized_integral, aux he, hm]

end Reindex

end QuarticField
end
