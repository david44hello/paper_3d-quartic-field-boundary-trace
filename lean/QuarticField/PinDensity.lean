-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SeparatedPins

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered LatticeGibbs.Quartic

variable {n s : ℕ} {p : Parameters} {A : Torus n s → Prop}
  {L : In A → Prop} {w D : ℝ} {C : Finset Space}
  {h : Torus n s → ℝ} {x x' : Out L → ℝ} {y y' : Out A → ℝ}

def markNorm (p : Parameters) (_L : In A → Prop) (h : Torus n s → ℝ) (y : Out A → ℝ) :=
  cutZ (Jl A (interaction n adj)) (source A (interaction n adj) h y)
    (quad p n _) (quartic p n _) (mesh n)

def pinDensity (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) (y : Out A → ℝ) :=
  markedMass p L h x y / markNorm p L h y

theorem norm_pos (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ) (y : Out A → ℝ) :
    0 < markNorm p L h y := by
  unfold markNorm
  rw [fraction _ _ _ _ _ (qpos p n)]
  exact mul_pos (Cut.admitted_pos (mesh_pos n) p.positive (p.bare n) _ _ Finset.univ)
    (partitionFn_pos _ _ _ _ (qpos p n))

theorem density_pos (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) (y : Out A → ℝ) : 0 < pinDensity p L h x y :=
  div_pos (marked_mass_pos p L h x y) (norm_pos p L h y)

theorem mark_integral (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ) (y : Out A → ℝ) :
    markNorm p L h y = (∫ x in rangeSet (Out L) (mesh n), markedMass p L h x y) ∧
    IntegrableOn (fun x => markedMass p L h x y) (rangeSet (Out L) (mesh n)) :=
  decomposition L (source A (interaction n adj) h y) (quad p n _) (quartic p n _)
    (mesh n) (J := Jl A (interaction n adj)) (fun i j => Cut.bonds_symm n i.val j.val) (qpos p n)

/-- The normalized density acts on the actual cut law, for all choices
of the exterior data including endpoints. -/
theorem density_test (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ) (y : Out A → ℝ)
    {G : (Out L → ℝ) → ℝ} (hg : Measurable G) (hb : ∀ x, |G x| ≤ 1) :
    let μ := normalized (Split.law A (interaction n adj) h (quad p n _) (quartic p n _) y)
      (rangeSet (In A) (mesh n))
    (∫ φ, G (right L φ) ∂μ) =
      ∫ x in rangeSet (Out L) (mesh n), pinDensity p L h x y * G x := by
  dsimp only
  simp only [pinDensity, div_mul_eq_mul_div, integral_div]
  exact normalized_right_eq L (J := Jl A (interaction n adj)) (source A (interaction n adj) h y)
    (quad p n _) (quartic p n _) (mesh n) (fun i j => Cut.bonds_symm _ _ _)
    (qpos p n) hg hb

theorem density_one (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ) (y : Out A → ℝ) :
    (∫ x in rangeSet (Out L) (mesh n), pinDensity p L h x y) = 1 := by
  unfold pinDensity
  rw [integral_div,← (mark_integral p L h y).1,div_self (norm_pos p L h y).ne']

/-- The density of the second set, including any overall normalization,
cancels from the four-point comparison. -/
theorem MarkedBound.joint (bd : MarkedBound p n w D) (cov : Covered L C w)
    (cap : Cut.FieldCap (interaction n adj) h (mesh n))
    (hy : y ∈ rangeSet (Out A) (mesh n)) (hy' : y' ∈ rangeSet (Out A) (mesh n))
    (far : Far C w y y') (hx : x ∈ rangeSet (Out L) (mesh n))
    (hx' : x' ∈ rangeSet (Out L) (mesh n))
    (q : (Out A → ℝ) → ℝ) (hq : 0 < q y) (hq' : 0 < q y') :
    let F := fun i j => pinDensity p L h i j * q j
    |Real.log (F x y * F x' y' / (F x y' * F x' y))| ≤ D*C.card := by
  have hu := bd s A L C cov h cap y hy y' hy' far x hx x' hx'
  have hv := bd s A L C cov h cap y' hy' y hy far.symm x hx x' hx'
  let f := markedMass p L h
  have a := mul_pos (marked_mass_pos p L h x y) (marked_mass_pos p L h x' y')
  have b := mul_pos (marked_mass_pos p L h x y') (marked_mass_pos p L h x' y)
  have eq : (pinDensity p L h x y * q y * (pinDensity p L h x' y' * q y')) /
      (pinDensity p L h x y' * q y' * (pinDensity p L h x' y * q y)) =
      f x y * f x' y' / (f x y' * f x' y) := by
    have hn := norm_pos p L h y
    have hn' := norm_pos p L h y'
    have hx₀ := marked_mass_pos p L h x y'
    have hx₁ := marked_mass_pos p L h x' y
    unfold pinDensity f
    field_simp
  dsimp only
  rw [eq,abs_le]
  constructor
  · rw [neg_le,← Real.log_inv,inv_div]
    exact (Real.log_le_iff_le_exp (div_pos b a)).mpr ((div_le_iff₀ a).mpr hv)
  · exact (Real.log_le_iff_le_exp (div_pos a b)).mpr ((div_le_iff₀ b).mpr hu)

theorem MarkedBound.density (bd : MarkedBound p n w D) (cov : Covered L C w)
    (cap : Cut.FieldCap (interaction n adj) h (mesh n))
    (hy : y ∈ rangeSet (Out A) (mesh n)) (hy' : y' ∈ rangeSet (Out A) (mesh n))
    (far : Far C w y y') (hx : x ∈ rangeSet (Out L) (mesh n)) :
    pinDensity p L h x y ≤ Real.exp (D*C.card) * pinDensity p L h x y' := by
  rw [pinDensity,pinDensity,← mul_div_assoc, div_le_div_iff₀ (norm_pos p L h y)
    (norm_pos p L h y'), (mark_integral p L h y).1, (mark_integral p L h y').1,
    ← integral_const_mul,← integral_const_mul]
  refine setIntegral_mono_on ((mark_integral p L h y').2.const_mul _)
    ((mark_integral p L h y).2.const_mul _) (range_meas _ _) ?_
  intro u hu
  rw [mul_assoc]
  exact bd s A L C cov h cap y hy y' hy' far x hx u hu

end Comparison

end QuarticField
end
