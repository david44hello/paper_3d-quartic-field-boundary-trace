-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace Surface
variable {I : Type} [Fintype I]

theorem pinned_nn (spin : Inputs.PairInequalities) {J : I → I → ℝ} (r m : I → ℝ)
    {L : ℝ} (hl : 0 < L) (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j) (i j : I) :
    0 ≤ pinnedPair J r L m i j := by
  unfold pinnedPair
  split
  · split
    · exact spin.positive {a : I // m a = 0} (fun x y => J x.val y.val)
        (fun x => r x.val) L (fun x y => sym x.val y.val) (fun x y => nn x.val y.val) hl _ _
    · exact le_rfl
  · exact le_rfl

end Surface
namespace Inputs
open Surface

end Inputs

namespace Surface
open QuarticField.Geometry Finset
variable {n s : ℕ}

def dirichlet (p : Parameters) (m : Torus n s → ℝ) :=
  pinnedPair (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n^3) m

/-- At every point of the surface the bulk weight costs at most a². -/
theorem weight_upper {ρ : Torus n s → ℝ} (i : Torus n s)
    (ha : mesh n ≤ ρ i) (h1 : ρ i ≤ 1) : weight ρ i ≤ mesh n ^ 2 := by
  have hp := mesh_pos n
  have hpi := hp.trans_le ha
  have hr : mesh n ≤ ρ i ^ (3/4 : ℝ) := by
    refine ha.trans ?_
    conv_lhs => rw [← Real.rpow_one (ρ i)]
    exact Real.rpow_le_rpow_of_exponent_ge hpi h1 (by norm_num)
  unfold weight
  rw [Real.rpow_neg hpi.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hpi _)]
  exact (pow_succ _ 2).trans_le (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

def exitCost (c U : ℝ) := 1/c + 6*(4*U)/c

/-- Integrated weighted exit bound from the collar. -/
theorem torus_exit (spin : Inputs.PairInequalities) (exit : Inputs.SimonLieb)
    (p : Parameters) (m ρ : Torus n s → ℝ) (k : ℝ) {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U)
    (ha : ∀ i, mesh n ≤ ρ i) (h1 : ∀ i, ρ i ≤ 1)
    (hsize : ∀ t, m t ≠ 0 → c * mesh n ^ 2 ≤ m t)
    (hedge : ∀ u t, m u = 0 → m t ≠ 0 → adj u t → ρ u ≤ 4 * mesh n)
    (collar : ∀ u, (∑ x, weight ρ x * dirichlet p m x u) ≤ U * ρ u)
    (z : Torus n s) (hz : m z ≠ 0) :
    (∑ i, weight ρ i * torusPair p m k i z) ≤ exitCost c U * row m (torusPair p m k) z := by
  let E := crossing (interaction n adj) m
  have he (u t) : 0 ≤ E u t := by
    unfold E crossing
    split
    · exact Cut.bonds_nonneg _ _ _
    · exact le_rfl
  have he0 (t) (ht : m t = 0) (u) : E u t = 0 := by simp [E, crossing, ht]
  have hd (t) : ∑ u, E u t ≤ 6*mesh n := by
    rw [← degree t]
    refine sum_le_sum fun u _ => ?_
    rw [Cut.bonds_symm n t u]
    unfold E crossing
    split
    · exact le_rfl
    · exact Cut.bonds_nonneg _ _ _
  have hu (u t) (h : E u t ≠ 0) :
      (∑ i, weight ρ i * dirichlet p m i u) ≤ 4 * U * mesh n := by
    unfold E crossing interaction at h
    split at h
    next h' =>
      split at h
      next hadj =>
        exact (collar u).trans ((mul_le_mul_of_nonneg_left
          (hedge u t h'.1 h'.2 hadj) hU).trans_eq (by ring))
      next => exact False.elim (h rfl)
    next => exact False.elim (h rfl)
  have hf := exit_flux (mesh_pos n) hc (mul_nonneg (by norm_num) hU) he hsize he0 hd hu
  have hl := mul_pos p.positive (pow_pos (mesh_pos n) 3)
  have hpin (i) (hi : m i ≠ 0) : weight ρ i ≤ 1/c * m i := by
    refine (weight_upper i (ha i) (h1 i)).trans ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
    exact hsize i hi
  have hrow : row m (torusPair p m k) z = ∑ i, m i * torusPair p m k i z :=
    sum_congr rfl fun i _ => congrArg (m i * ·) (torus_symm p m k z i)
  rw [hrow]
  exact exit_estimate (fun i => torus_nn spin p m k i z)
    (fun i => (pow_pos (mesh_pos n) 3).le.trans
      (weight_one i ((mesh_pos n).trans_le (ha i)) (h1 i)))
    (pinned_nn spin _ m hl (Cut.bonds_symm n) (Cut.bonds_nonneg n)) he hpin
    (fun i hi => exit _ _ _ m _ k (Cut.bonds_symm n) (Cut.bonds_nonneg n) no_loop hl i z hi hz) hf

end Surface

end QuarticField
end
