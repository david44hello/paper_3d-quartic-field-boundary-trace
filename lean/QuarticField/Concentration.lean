-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MassGap
public import QuarticField.SignedRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open Laplace Buffered
variable {p : Parameters} {n R : ℕ}

theorem eight (h : 0 < R) : side (4*R-1) = 8*R := by unfold side; omega

def embed (n R : ℕ) (z : ↥(cube n R)) := Critical.wrap n (4*R-1) z.val

theorem radius_bound {x : Site} (hx : x ∈ cube n R) :
    Geometry.radius x ≤ Critical.width n R := by
  rw [Critical.radius_le]
  intro i
  have hh := Shifted.cube_iff.mp hx i
  have he : (Critical.width n R:ℤ) = (R:ℤ)*2^(n+1) := by
    unfold Critical.width
    push_cast; rfl
  omega

theorem embed_inj (n : ℕ) (hr : 0 < R) : Function.Injective (embed n R) := by
  have ht := Critical.room (n := n) (eight hr).ge
  have hw : 0 < Critical.width n R := by unfold Critical.width; positivity
  have hi (z : ↥(cube n R)) : Critical.coord (embed n R z) = z.val :=
    Critical.unroll (fun _ => rfl) (by have := radius_bound z.property; omega)
  exact fun x y h => Subtype.ext ((hi x).symm.trans ((congrArg Critical.coord h).trans (hi y)))

def direction (n R : ℕ) (i : Torus n (4*R-1)) :=
  if i ∈ Set.range (embed n R) then mesh n ^ 3 else 0

theorem direction_range (n R : ℕ) (i) : direction n R i ∈ Icc 0 (mesh n^3) := by
  have ha := (pow_pos (mesh_pos n) 3).le
  unfold direction
  split <;> simp [ha]

theorem direction_M (hr : 0 < R) (φ : Torus n (4*R-1) → ℝ) :
    magnetization n R (onTorus φ) = M (direction n R) φ := by
  unfold magnetization M
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective _ (embed_inj n hr) _ _ ?_ ?_
  · intro j hj
    simp [direction,hj]
  · intro z
    rw [direction,ite_eq_left (Set.mem_range_self z)]
    rfl

theorem direction_total (n : ℕ) (hr : 0 < R) :
    ∑ i, direction n R i ≤ 512*(R:ℝ)^3 := by
  refine (Finset.sum_le_sum fun i _ => (direction_range n R i).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_comm,
    PeriodicMass.volume_eq, eight hr]
  push_cast
  ring

theorem torus_moment (p : Parameters) (hr : 0 < R) {B δ : ℝ} (hb : 0 ≤ B)
    (hrow : ∀ u : ℝ, |u| ≤ δ → ∀ j,
      row (fieldLaw p n (4*R-1) (Affine.move (constant n (4*R-1) p.field)
        (direction n R) u)) (direction n R) j ∈ Icc 0 B) :
    ∃ m : ℝ, ∀ t : ℝ, |t| ≤ δ →
      let Q := (innerPeriodic p n R).toMeasure
      let F := fun φ => Real.exp (t * (magnetization n R φ - m))
      Integrable F Q ∧ (∫ φ, F φ ∂Q) ≤ Real.exp (512*B*t^2*(R:ℝ)^3) := by
  let s := 4*R-1
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h := constant n s p.field
  let r := quad p n (Torus n s)
  let l := quartic p n (Torus n s)
  let g := direction n R
  have hg : 0 ≤ g := fun i => (direction_range n R i).1
  let m := Laplace.average J h r l g 0
  refine ⟨m,fun t ht => ?_⟩
  have ha : 0 ≤ (∑ i, g i) * B := mul_nonneg (Finset.sum_nonneg fun i _ => hg i) hb
  have hx := Laplace.concentration J h r l g (qpos p n) (t := t) ha
    (fun u hu => variance_bound J h r l g (qpos p n) hg u (hrow u (hu.trans ht)))
  have hm : Measurable (fun φ => Real.exp (t * (magnetization n R φ - m))) :=
    (measurable_const.mul ((magnetization_meas n R).sub measurable_const)).exp
  dsimp only [innerPeriodic]
  rw [ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable onTorus_meas.aemeasurable,
    integral_map onTorus_meas.aemeasurable hm.aestronglyMeasurable,
    show (periodic p n (4*R-1)).toMeasure = fieldLaw p n (4*R-1) h from periodic_eq p n s p.field]
  simp only [Function.comp_def,direction_M hr]
  refine ⟨hx.1,hx.2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (direction_total n hr) hb)
    (sq_nonneg t)).trans_eq (by ring)

theorem of_response (h : ResponseBound p) : Concentration p := by
  obtain ⟨δ,B,hδ,hB,he⟩ := h
  have ht : Tendsto (fun R : ℕ => (√(R:ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨512*B,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with R hR hr
  filter_upwards [he] with n hn
  exact torus_moment p hr hB (fun u hu => hn _ _ (direction_range n R) u (hu.trans hR.le))

theorem criterion {K : Specification} (spin : Inputs.SpinInequalities)
    (h : Mesh.InteriorApprox p K) (hex : ∃ P, DLR p K P) (hc : SurfaceCost p)
    (ghs : Inputs.GHS p) (hm : UniformMean p) (hu : p.field ≠ 0 ∨ UniformSusceptibility p) :
    ∃! P, DLR p K P :=
  unique_of_cost spin h hex hc (of_response (hu.elim (nonzero_response spin ghs hm)
    (susceptibility_response spin)))

end BoundaryCost

end QuarticField
end
