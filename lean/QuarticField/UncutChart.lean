-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HalfCube
public import QuarticField.MeanError

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BlockChart
open Split Buffered
variable {I : Type} [Fintype I] {p : Parameters} {n : ℕ} {B : Finset Site}
  {J : I → I → ℝ} {h : I → ℝ}

theorem Chart.uncut (c : Chart p n B J h) (i : ↥B) (y : Out c.A → ℝ) :
    kernel c.A J h (quad p n I) (quartic p n I) (fun φ => φ (c.e i).val) y =
      Cut.spinMean (pinned p n B (c.pin y)).toMeasure i := by
  unfold kernel Split.law
  simp_rw [join_left]
  rw [Reindex.integral c.e (J := Cut.freeBonds n B) (K := Jl c.A J)
    (h := PinOrder.source p n B (c.pin y)) (g := Split.source c.A J h y)
    (r := quad p n ↥B) (l := quartic p n ↥B)
    (s := left c.A (quad p n I)) (m := left c.A (quartic p n I))
    c.bonds (c.fields y) (fun _ => rfl) (fun _ => rfl) (qpos p n)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) c.e x i)

end BlockChart

namespace TorusChart
open Split BlockChart Critical
variable {n s : ℕ} {B : Finset Site} (hf : Fits n s B)

def allowed (hf : Fits n s B) : Set (Out (inside (n := n) (s := s) B) → ℝ) :=
  {y | ∀ j, |y (layer hf j)| ≤ (mesh n)⁻¹}

theorem allowed_meas : MeasurableSet (allowed hf) := by
  unfold allowed
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _).abs measurable_const

def event (hf : Fits n s B) := right (inside B) ⁻¹' allowed hf

theorem event_meas : MeasurableSet (event hf) := right_measurable _ (allowed_meas hf)

def shell (n s : ℕ) (B : Finset Site) := (exteriorSites B).image (wrap n s)

theorem event_eq : event hf = Cut.admitted (mesh n) (shell n s B) := by
  ext φ
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [one_div]
    exact h ⟨j,hj⟩
  · intro h j
    rw [← one_div]
    exact h _ (Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩)

theorem interior (p : Parameters) (i : ↥B) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ η : Pins B, admissible n η → Cut.spinMean (pinned p n B η).toMeasure i ≤ C) :
    (∫ φ in event hf, φ (wrap n s i.val) ∂(periodic p n s).toMeasure) ≤ C := by
  let d := chart hf p
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h := Laplace.constant n s p.field
  let r := Buffered.quad p n (Torus n s)
  let l := Buffered.quartic p n (Torus n s)
  have he : (periodic p n s).toMeasure = LatticeGibbs.Quartic.gibbsMeasure J h r l :=
    Laplace.periodic_eq p n s p.field
  have hi := LatticeGibbs.Quartic.integrable_weight_mul_eval J h r l
    (Buffered.qpos p n) (MvPolynomial.X (d.e i).val)
  simp only [MvPolynomial.eval_X] at hi
  rw [he]
  refine signed_on_good d.A J h r l (Cut.bonds_symm n) (Buffered.qpos p n)
    (allowed_meas hf) (F := fun φ => φ (d.e i).val) hi hc ?_
  intro y hy
  exact (d.uncut i y).trans_le (hm (d.pin y) hy)

end TorusChart

end QuarticField
end
