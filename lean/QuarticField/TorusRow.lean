-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.Deriv
public import QuarticField.RowResponse
public import QuarticField.Average

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Laplace
open QuarticField.Affine LatticeGibbs.Quartic Cut
variable {p : Parameters} {n s : ℕ}

def constant (n s : ℕ) (u : ℝ) : Torus n s → ℝ := fun _ => mesh n^3 * u

theorem periodic_eq (p : Parameters) (n s : ℕ) (u : ℝ) :
    (periodic {p with field := u} n s).toMeasure = fieldLaw p n s (constant n s u) := by
  unfold periodic QuarticField.law
  simp only [coe_gibbsLaw,add_zero]
  rfl

theorem periodic_zero (p : Parameters) (n s : ℕ) :
    (periodic {p with field := 0} n s).toMeasure = fieldLaw p n s 0 := by
  rw [periodic_eq, show constant n s 0 = 0 by ext; simp [constant]]

theorem positive (spin : Inputs.SpinInequalities) (p : Parameters) (h : Torus n s → ℝ)
    (i j) : 0 ≤ cov (fieldLaw p n s h) i j :=
  (spin.covariance _ _ _ _ _ (mesh_pos n) p.positive (bonds_symm n) (bonds_nonneg n) h i j).1

theorem symmetric (p : Parameters) (h : Torus n s → ℝ) (i j) :
    cov (fieldLaw p n s h) i j = cov (fieldLaw p n s h) j i := by
  rw [cov,cov,mul_comm (spinMean _ i)]
  exact congrArg (· - spinMean (fieldLaw p n s h) j * spinMean (fieldLaw p n s h) i)
    (integral_congr_ae (ae_of_all _ fun φ => mul_comm (φ i) (φ j)))

theorem chi_bound (spin : Inputs.SpinInequalities) (p : Parameters)
    (h : Torus n s → ℝ) {g : Torus n s → ℝ} (hg : ∀ i, g i ≤ mesh n^3) (j) :
    row (fieldLaw p n s h) g j ≤ susceptibility p n s := by
  refine (row_mono (positive spin p h) (g := fun _ => mesh n^3) hg j).trans ?_
  unfold row
  change _ ≤ mesh n ^ 3 * ∑ x : Torus n s,
    ∫ φ, φ 0 * φ x ∂(PeriodicMass.torus p s n p.mass).toMeasure
  rw [← Finset.mul_sum, ← PeriodicMass.row_invariant p s n p.mass j]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (pow_pos (mesh_pos n) _).le
  rw [symmetric p h, PeriodicMass.torus, periodic_zero]
  exact (spin.covariance _ _ _ _ _ (mesh_pos n) p.positive (bonds_symm n) (bonds_nonneg n) h j i).2

end Laplace

namespace Inputs
open Laplace Cut

end Inputs

namespace Laplace
open QuarticField.Affine Cut
variable {p : Parameters} {n s : ℕ}

theorem ghs_bound (ghs : Inputs.GHS p) {h : Torus n s → ℝ} (hh : 0 ≤ h) (j) :
    row (fieldLaw p n s h) h j ≤ spinMean (fieldLaw p n s h) j := by
  have hd := coordinate_deriv (interaction n adj) 0 (fun _ => diagonal p n)
    (fun _ => p.coupling * mesh n^3) h (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) 1 j
  have hm (u : ℝ) : move 0 h u = fun i => u * h i := by ext; simp [move]
  simp only [shifted, hm, one_mul] at hd
  have ht := (ghs n s h hh j).le_slope_of_hasDerivAt
    (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) zero_le_one zero_lt_one hd
  have hz : spinMean (fieldLaw p n s 0) j = 0 := by
    have he := flip_mean (interaction n adj) 0 (p.bare n) (mesh_pos n) p.positive j
    rw [neg_zero] at he
    unfold fieldLaw
    linarith
  simp only [slope_def_field, one_mul, zero_mul, ← Pi.zero_def, hz, sub_zero, div_one] at ht
  exact ht

/-- The uniform mean estimate at a fixed positive field, independent
of the large side. -/
def UniformMean (p : Parameters) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ s, ∀ j,
    spinMean (fieldLaw p n s (constant n s u)) j ≤ C

theorem positive_field (spin : Inputs.SpinInequalities) (ghs : Inputs.GHS p)
    {h g : Torus n s → ℝ} {u v C : ℝ} (hu : 0 < u)
    (hlo : ∀ i, mesh n^3*u ≤ h i) (hhi : h ≤ constant n s v)
    (hg : ∀ i, g i ≤ mesh n^3) (j)
    (hm : spinMean (fieldLaw p n s (constant n s v)) j ≤ C) :
    row (fieldLaw p n s h) g j ≤ C/u := by
  have hh : 0 ≤ h := fun i => (mul_pos (pow_pos (mesh_pos n) _) hu).le.trans (hlo i)
  have ht : (fun i => u * g i) ≤ h := fun i =>
    (mul_le_mul_of_nonneg_left (hg i) hu.le).trans ((mul_comm _ _).trans_le (hlo i))
  have hr := row_mono (positive spin p h) ht j
  rw [row_scale] at hr
  rw [le_div_iff₀' hu]
  exact hr.trans ((ghs_bound ghs hh j).trans
    (((spin.finite _ _ _ _ _ (mesh_pos n) p.positive (bonds_symm n)
      (bonds_nonneg n)).association _ _ hhi j).trans hm))

end Laplace

end QuarticField
end
