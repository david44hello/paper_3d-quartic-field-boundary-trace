-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.InteriorGap
public import QuarticField.CriticalGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Shifted
variable {p : Parameters} {n R : ℕ}

def inBox (φ : ↥(cube n (2*R)) → ℝ) (z : ↥(cube n R)) : ℝ := φ (expand z)

theorem inBox_meas : Measurable (inBox (n := n) (R := R)) :=
  Measurable.of_eval fun z => measurable_pi_apply (expand z)

def innerLaw (p : Parameters) (n R : ℕ) (b : Bool) : ProbabilityMeasure (↥(cube n R) → ℝ) :=
  (cutPinned p n (cube n (2*R)) (fixedPins n (2*R) b)).map inBox

def onTorus (φ : Torus n (4*R-1) → ℝ) (z : ↥(cube n R)) : ℝ :=
  φ (Critical.wrap n (4*R-1) z.val)

theorem onTorus_meas : Measurable (onTorus (n := n) (R := R)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def innerPeriodic (p : Parameters) (n R : ℕ) : ProbabilityMeasure (↥(cube n R) → ℝ) :=
  (periodic p n (4*R-1)).map (onTorus (R := R))

def magnetization (n R : ℕ) (φ : ↥(cube n R) → ℝ) :=
  mesh n^3 * ∑ z, φ z

theorem magnetization_meas (n R : ℕ) : Measurable (magnetization n R) := by
  unfold magnetization
  fun_prop

theorem inner_mean (p : Parameters) (n R : ℕ) (b : Bool) :
    Integrable (magnetization n R) (innerLaw p n R b).toMeasure ∧
    (∫ φ, magnetization n R φ ∂(innerLaw p n R b).toMeasure) =
      mesh n^3 * ∑ z : ↥(cube n R), mean p n (2*R) b (expand z) := by
  have hi (z : ↥(cube n R)) (_ : z ∈ Finset.univ) :=
    cut_integrable p n (cube n (2*R)) (fixedPins n (2*R) b) (expand z)
  unfold innerLaw
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (magnetization_meas n R).aestronglyMeasurable inBox_meas.aemeasurable,
    integral_map inBox_meas.aemeasurable (magnetization_meas n R).aestronglyMeasurable]
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  unfold magnetization inBox
  rw [integral_const_mul, integral_finsetSum _ hi]
  rfl

/-- Surface-order comparison of the actual restrictions to Q_R. -/
def SurfaceCost (p : Parameters) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ b,
    (innerLaw p n R b).toMeasure ≤
      ENNReal.ofReal (2 * Real.exp (C*(R:ℝ)^2)) • (innerPeriodic p n R).toMeasure

/-- The centering may be chosen separately at each mesh and radius. -/
def Concentration (p : Parameters) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n in atTop, ∃ m : ℝ,
    ∀ t : ℝ, |t| ≤ (√(R:ℝ))⁻¹ →
    let Q := (innerPeriodic p n R).toMeasure
    let F := fun φ => Real.exp (t * (magnetization n R φ - m))
    Integrable F Q ∧ (∫ φ, F φ ∂Q) ≤ Real.exp (D*t^2*(R:ℝ)^3)

theorem influence (hc : SurfaceCost p) (hd : Concentration p) : Influence p := by
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨D,hD,hd⟩ := hd
  refine ⟨2*(C+1+D), by positivity, ?_⟩
  filter_upwards [hc,hd,eventually_gt_atTop 0] with R hcost hconc hR
  filter_upwards [hcost,hconc] with n hcost hconc
  obtain ⟨m,hconc⟩ := hconc
  have hpos : 0 ≤ (√(R:ℝ))⁻¹ := by positivity
  have hi := (hconc (√(R:ℝ))⁻¹ (abs_of_nonneg hpos).le).1
  have hj := (hconc (-(√(R:ℝ))⁻¹) (by rw [abs_neg,abs_of_nonneg hpos])).1
  obtain ⟨hp,ep⟩ := inner_mean p n R true
  obtain ⟨hm,em⟩ := inner_mean p n R false
  have hav := averaged (show (1:ℝ) ≤ R by exact_mod_cast hR) hC hD
    (mesh_pos n) (card_pos n hR) (volume_lower n hR) (magnetization n R) m hp hm
    (hcost true) (hcost false)
    ((hi.smul_measure ENNReal.ofReal_ne_top).mono_measure (hcost true))
    ((hj.smul_measure ENNReal.ofReal_ne_top).mono_measure (hcost false)) hconc
  rw [ep, em, ← mul_sub, mul_div_mul_left _ _ (pow_pos (mesh_pos n) 3).ne',
    ← Finset.sum_sub_distrib] at hav
  exact from_average hR hav

theorem unique_of_cost {K : Specification} (spin : Inputs.SpinInequalities)
    (h : Mesh.InteriorApprox p K) (hex : ∃ P, DLR p K P)
    (hc : SurfaceCost p) (hd : Concentration p) : ∃! P, DLR p K P :=
  uniqueness spin h (influence hc hd).coalesces hex

end BoundaryCost

end QuarticField
end
