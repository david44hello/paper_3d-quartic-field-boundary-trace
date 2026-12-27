-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalSpin
public import QuarticField.SurfaceCost
public import QuarticField.Unbounded

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open Inputs
variable {p : Parameters} {K : Specification}

/-- Only deterministic, uncut sequences of boxes with an extreme choice
of pins are needed for extracting the two endpoints. -/
def CompactBoxes (p : Parameters) : Prop :=
  ∀ (n r : ℕ → ℕ), Tendsto n atTop atTop → Tendsto r atTop atTop →
    ∀ b : Bool, ∃ Q, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      LocalWeak (fun j => fixedBox p (n (σ j)) (r (σ j)) b) Q

theorem box_limit {n r : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop atTop)
    {b : Bool} {Q : State} (hq : LocalWeak (fun j => fixedBox p (n j) (r j) b) Q) :
    BoxLimit p Q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (eventually_gt_atTop 0))
  let σ := fun i : ℕ => i+N
  have hσ : Tendsto σ atTop atTop := tendsto_add_atTop_nat _
  refine ⟨n ∘ σ,fun i => cube (n (σ i)) (r (σ i)),fun i => fixedBox p (n (σ i)) (r (σ i)) b,
    ⟨hn.comp hσ,fun i => cube_region (hN _ (Nat.le_add_left _ _)),?_⟩,
    fun _ => deterministic_mixture _ _ _ _ (fixed_admissible _ _ _),hq.subseq hσ⟩
  intro M
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (hr.comp hσ)).eventually
    (eventually_gt_atTop M)] with i hi
  exact fun x hx => (mem_cube (hN (i+N) (by omega)) x).mpr (hx.trans_lt hi)

theorem CompactBoxes.exists_limit (tight : CompactBoxes p) : ∃ Q, BoxLimit p Q := by
  obtain ⟨Q,σ,hσ,hq⟩ := tight id id tendsto_id tendsto_id true
  exact ⟨Q,box_limit hσ.tendsto_atTop hσ.tendsto_atTop hq⟩

theorem CompactBoxes.clusters (tight : CompactBoxes p) (spin : SpinInequalities)
    (fixed : Comparison.FixedDistance p) (common : CommonLaws p K) : Clusters p K := by
  intro n r hn hr b
  obtain ⟨Q,σ,hσ,hq⟩ := tight n r hn hr b
  have h := box_limit (n := n ∘ σ) (r := r ∘ σ) (p := p) (b := b)
    (hn.comp hσ.tendsto_atTop) (hr.comp hσ.tendsto_atTop) hq
  exact ⟨Q,h.dlr (uniform_densities spin fixed) common,σ,hσ,hq⟩

theorem bounded_markov
    (spin : SpinInequalities) (pair : PairInequalities) (add : AddBonds)
    (ghs : GHS p) (hm : InteriorMean p)
    (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p) (fixed : Comparison.FixedDistance p) (common : CommonLaws p K)
    (tight : CompactBoxes p) (back : ∀ P, DLR p K P → BoxLimit p P)
    (ap : InteriorApprox p K) : BoundedMarkov p K :=
  BoundaryCost.bounded_markov spin pair add ghs hm dom small dir bump fixed.quarter common
    (uniform_densities spin fixed) tight.exists_limit back ap

theorem unbounded_markov (spin : SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : CompactBoxes p)
    (ap : InteriorApprox p K) (pred : SoftOrder.LocalizedTests p K) : UnboundedMarkov p K :=
  SoftOrder.unbounded spin (tight.clusters spin fixed common) ap pred

/-- Uniqueness above the critical mass needs no converse approximation
of arbitrary states by a full growing sequence. The one-test interior
approximation suffices. -/
theorem above (spin : SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : CompactBoxes p) (ap : InteriorApprox p K)
    (ray : hotMasses p = Ioi (criticalMass p)) (hm : criticalMass p < p.mass) :
    ∃! P, DLR p K P := by
  have hh : p.mass ∈ hotMasses p := ray.symm ▸ Set.mem_Ioi.mpr hm
  obtain ⟨P,hP⟩ := tight.exists_limit
  exact BoundaryCost.unique_hot spin ap ⟨P,hP.dlr (uniform_densities spin fixed) common⟩
    (BoundaryCost.surface_cost spin fixed.quarter) hh

end Mesh

end QuarticField
end
