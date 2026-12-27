-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SingleReference
public import QuarticField.PredictionRisk

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Prediction
open Threshold Infrared CommonTrace

variable {p : Parameters} {D : Domain} {K : Set Space} {s : ℕ}
  {Q T : State} {f : ℕ → Test}

/-- The remaining risk hypothesis concerns only nonempty boundaries. -/
def SurfaceRisk (p : Parameters) : Prop :=
  ∀ D : Domain, (frontier D.val).Nonempty → ∀ᶠ j in atTop, ∃ f : ℕ → Test,
    DenseOnSurface (frontier D.val) f ∧ RiskEstimates p D (refIndex j) f

/-- A clopen subset of the ambient space is either empty or the whole
space. Boundedness excludes the latter. -/
theorem empty_of_frontier_empty (h : frontier D.val = ∅) : D.val = ∅ := by
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with he | he
  · exact he
  · have hb := D.property.2
    rw [he] at hb
    exact (NormedSpace.unbounded_univ ℝ Space hb).elim

theorem dense_empty : DenseOnSurface ∅ (fun _ => 0) := by
  intro b
  refine ⟨tsupport b,b.hasCompactSupport.isCompact,Subset.rfl,fun _ _ => ⟨0,?_,?_⟩⟩
  · change tsupport (0 : Space → ℝ) ⊆ tsupport b
    rw [tsupport_zero]
    exact empty_subset _
  · exact fun x hx => absurd hx (notMem_empty x)

section Empty
variable {d : ℕ} {b : Fin d → Test}

/-- All interior test functions vanish on the empty domain. A finite
lattice field sends each such test to zero. -/
private theorem empty_ramp (he : D.val = ∅)
    (hb : ∀ i, Orthants.Positive D.val (b i)) (a : Fin d → ℝ) (r : ℕ)
    (X : Field) (hx : ∀ g : Test, (∀ y, g y = 0) → X g = 0) :
    Ramp.cylinder b a r X = Ramp.cylinder b a r 0 := by
  apply congrArg (Ramp.product a r Finset.univ)
  funext i
  refine hx (b i) fun y => image_eq_zero_of_notMem_tsupport fun hy => ?_
  have h : y ∈ D.val := (hb i).1 hy
  rw [he] at h
  exact notMem_empty y h

theorem empty_ramp_box (he : D.val = ∅) (hb : ∀ i, Orthants.Positive D.val (b i))
    (a : Fin d → ℝ) (r n : ℕ) (B : Finset Site) (φ : ↥B → ℝ) :
    Ramp.cylinder b a r (boxField n B φ) = Ramp.cylinder b a r 0 :=
  empty_ramp he hb a r _ (fun g hg => by simp [boxField,hg])

theorem empty_ramp_torus (he : D.val = ∅) (hb : ∀ i, Orthants.Positive D.val (b i))
    (a : Fin d → ℝ) (r n s : ℕ) (φ : Torus n s → ℝ) :
    Ramp.cylinder b a r (torusField n s φ) = Ramp.cylinder b a r 0 :=
  empty_ramp he hb a r _ (fun g hg => by simp [torusField,hg])

theorem empty_ramp_layer (he : D.val = ∅) (hb : ∀ i, Orthants.Positive D.val (b i))
    (a : Fin d → ℝ) (r : ℕ) (p : Parameters) (n : ℕ) (X : Field) :
    layer p D (Ramp.cylinder b a r) n X = Ramp.cylinder b a r 0 := by
  unfold layer mean
  simp only [empty_ramp_box he hb a r]
  simp

/-- With empty frontier the constant prediction uses zero coordinates
and is exact on every mesh, including the first one. -/
theorem finite_empty (h : frontier D.val = ∅) (p : Parameters) (s : ℕ) (f : ℕ → Test) :
    FiniteEstimates p D s f := by
  have he := empty_of_frontier_empty h
  intro d b a r hb ε hε
  refine ⟨0,Fin.elim0,fun _ => Ramp.cylinder b a r 0,continuous_const,
    fun _ => (ExteriorTests.Test01.ramp hb a r).basic.2 0,Eventually.of_forall fun n => ?_⟩
  simp only [empty_ramp_layer he hb a r,sub_self,abs_zero,integral_zero]
  exact hε.le

end Empty

/-- At a fixed reference side, prescribe the very family used in the
risk estimate. Membership of the reference law in this common family
supplies convergence in measure for every selected coordinate. -/
theorem finite_of_prescribed_risk (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (enc : Encloses D.val s) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (hac : T.toMeasure ≪ Q.toMeasure)
    (hd : DenseOnSurface (frontier D.val) f) (risk : RiskEstimates p D s f) :
    FiniteEstimates p D s f := by
  have hex := ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison
  have hen := smooth_energy (Heat.sampling heat hk hs small) hk (h.gaussian p.mass)
    h.pair h.chart hq
  obtain ⟨γ,hγ,carry⟩ := prescribed (uniform_densities h.spin h.comparison) hex enc ht
    hq.2.1 hac hk room hen hd 0
  have hT : T ∈ family p D 0 := Or.inl (Or.inl ⟨s,Nat.zero_le _,enc,ht⟩)
  intro d b a r hb
  exact finite_estimates_of_risk (p := p) carry hγ.1 hT heat hk hs room small
    (h.gaussian p.mass) h.pair h.chart hq ht risk b a r hb

/-- Fixed-side version for use when the reference pair and dense family
are already given. -/
theorem from_risk (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (enc : Encloses D.val s) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (hac : T.toMeasure ≪ Q.toMeasure)
    (hd : DenseOnSurface (frontier D.val) f) (risk : RiskEstimates p D s f) :
    ∃ (γ : TraceMap) (κ : InteriorKernel D.val),
      SharpTrace D.val (family p D 0) γ ∧ validFor p D 0 γ κ :=
  from_finite h heat hk hs room small enc hq ht hac hd
    (finite_of_prescribed_risk h heat hk hs room small enc hq ht hac hd risk)

/-- On each sufficiently large reference torus, obtain the finite
estimates with the supplied family. The empty case works for every side. -/
theorem surface_prediction_of_risk (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (risk : SurfaceRisk p) : SurfacePrediction p := by
  intro D
  rcases (frontier D.val).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun j =>
      ⟨fun _ => 0,by rw [he]; exact dense_empty,finite_empty he p (refIndex j) _⟩
  obtain ⟨r,hr⟩ := D.property.2.closure.subset_closedBall (0 : Space)
  let L := Metric.closedBall (0 : Space) (r+1)
  have hl : IsCompact L := isCompact_closedBall _ _
  have halo := hr.trans (Metric.closedBall_subset_ball (lt_add_one r))
  have room : frontier D.val ⊆ interior L :=
    frontier_subset_closure.trans (halo.trans Metric.ball_subset_interior_closedBall)
  filter_upwards [risk D hne, ReferencePair.reference_tilt h.bound h.chart h.modes,
    ref_tendsto.eventually (eventually_gt_atTop (4*(r+1)))] with j hj href hs
  obtain ⟨f,hd,hrisk⟩ := hj
  obtain ⟨Q,T,hq,ht,he⟩ := href
  have hc : L ⊆ chart (refIndex j) := Metric.closedBall_subset_ball (by linarith)
  have enc : Encloses D.val (refIndex j) :=
    ⟨0,halo.trans (Metric.ball_subset_closedBall.trans hc)⟩
  have small (x) (hx : x ∈ L) (y) (hy : y ∈ L) :
      dist x y < (side (refIndex j) : ℝ)/2 := by
    linarith only [hs,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,
      dist_triangle_right x y (0:Space)]
  have hac : T.toMeasure ≪ Q.toMeasure := by rw [he]; exact tilted_absolutelyContinuous _ _
  exact ⟨f,hd,finite_of_prescribed_risk h heat hl hc room small enc hq ht hac hd hrisk⟩

/-- The only risk estimates needed for the interior laws are those on
nonempty frontiers. The dense family is allowed to depend on the side. -/
theorem interior_laws_of_risk (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (risk : ∀ D : Domain, (frontier D.val).Nonempty → ∀ᶠ j in atTop, ∃ f : ℕ → Test,
      DenseOnSurface (frontier D.val) f ∧ RiskEstimates p D (refIndex j) f) :
    InteriorLaws p :=
  interior_laws h heat (surface_prediction_of_risk h heat risk)

end QuarticField.Prediction
end
