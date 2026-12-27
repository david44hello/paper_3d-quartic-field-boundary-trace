-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MeanTail
public import QuarticField.PairLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace HalfCube
open Laplace Cut Inputs LatticeGibbs.Quartic
variable {p : Parameters}

theorem same_mean (p : Parameters) (n s : ℕ) (i : Torus n s) :
    spinMean (periodic p n s).toMeasure i = spinMean (periodic p n s).toMeasure 0 := by
  have hb (j k : Torus n s) : interaction n adj (i+j) (i+k) = interaction n adj j k := by
    simp only [interaction,PeriodicMass.neighbor_add]
  have he := integral_gibbsMeasure_perm (interaction n adj) (fun _ => mesh n ^ 3 * p.field + 0)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n^3)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) (Equiv.addLeft i) hb
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun φ => φ 0)
  simp only [Equiv.coe_addLeft, add_zero] at he
  rw [show (periodic p n s).toMeasure = fieldLaw p n s (constant n s p.field) from
    Laplace.periodic_eq p n s p.field]
  exact he

theorem origin (p : Parameters) (n s : ℕ) {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hm : ∀ η : Pins (Geometry.cube (size n)), admissible n η →
      spinMean (pinned p n (Geometry.cube (size n)) η).toMeasure
        (Geometry.center (size n)) ≤ C)
    (hv : ∀ i, let μ := (periodic p n s).toMeasure
      mesh n^2 * ((∫ φ, φ i^2 ∂μ) - (spinMean μ i)^2) ≤ B)
    (he : (periodic p n s).toMeasure.real (TorusChart.event (fits n s))ᶜ ≤ mesh n^2 ∧
      (periodic p n s).toMeasure.real (TorusChart.event (fits n s))ᶜ ≤ 1/2) :
    spinMean (periodic p n s).toMeasure 0 ≤ 2*(C+B+1) := by
  have hi (d : ℕ) : Integrable (fun φ => φ 0 ^ d) (periodic p n s).toMeasure :=
    integrable_coord_pow _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) 0 d
  have hi' : Integrable (fun φ => φ 0) (periodic p n s).toMeasure := by simpa using hi 1
  have good := TorusChart.interior (fits n s) p (Geometry.center (size n)) hc hm
  rw [show Critical.wrap n s (Geometry.center (size n)).val = 0 by ext; simp [Critical.wrap,
    Geometry.center]] at good
  exact absorb hi' (hi 2) (mesh_pos n) hc hb (hv 0) (TorusChart.event_meas _) good he.2 he.1

/-- A fixed small cube and a fixed reference side give a bound uniform
over all tori. Only the pins on the neighboring layer are tested. -/
theorem periodic_mean (spin : SpinInequalities) (pair : PairInequalities)
    (add : AddBonds) (hm : InteriorMean p) (hb : ReferencePair.Bound p) :
    UniformMean p := by
  intro u hu
  let q : Parameters := {p with field := u}
  obtain ⟨C,hC,hc⟩ := uniform spin pair add hm hb u hu
  obtain ⟨B,hB,hv⟩ := variance q spin
  refine ⟨2*(C+B+1),by positivity,?_⟩
  filter_upwards [hc,hv,bad q spin] with n hn hvar he
  intro s i
  rw [← Laplace.periodic_eq, same_mean]
  exact origin q n s hC hB hn (hvar s) (he s)

end HalfCube

namespace BoundaryCost
open Inputs Laplace
variable {p : Parameters}

theorem concentration (spin : SpinInequalities) (pair : PairInequalities)
    (add : AddBonds) (ghs : GHS p) (hm : InteriorMean p)
    (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p) (hu : p.field ≠ 0 ∨ UniformSusceptibility p) : Concentration p := by
  have hb := Infrared.all_masses pair add dom small dir bump
  exact of_response (hu.elim (nonzero_response spin ghs
    (HalfCube.periodic_mean spin pair add hm hb)) (susceptibility_response spin))

theorem unique_hot {K : Specification} (spin : SpinInequalities)
    (h : Mesh.InteriorApprox p K) (hex : ∃ P, DLR p K P) (hc : SurfaceCost p)
    (hs : UniformSusceptibility p) : ∃! P, DLR p K P :=
  unique_of_cost spin h hex hc (of_response (susceptibility_response spin hs))

end BoundaryCost

end QuarticField
end
