-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusChart
public import QuarticField.PairConsequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open QuarticField.Geometry
namespace HalfCube

theorem plus_one (n : ℕ) : size n + 1 = 2^n := Nat.sub_add_cancel (show 0 < (2:ℕ)^n by positivity)

theorem extent_eq (n : ℕ) : extent n (size n) = 1/2 := by
  rw [extent,← Nat.cast_add_one,plus_one,mesh, inv_pow, pow_succ]
  push_cast
  field_simp

theorem fits (n s : ℕ) : TorusChart.Fits n s (Geometry.cube (size n)) := by
  intro i hi
  have h := Nat.add_le_add_right ((Geometry.mem_cube _ _).mp hi) 1
  rw [plus_one] at h
  have h1 : 2*2^n = 2^(n+1) := by ring
  have hs : 2 ≤ side s := by unfold side; omega
  have h2 : 2^(n+1) < period n s := by
    change _ < side s * 2^(n+1)
    exact lt_mul_of_one_lt_left (by positivity) hs
  exact (Nat.mul_le_mul_left 2 h).trans_lt (h1.trans_lt h2)

end HalfCube

namespace Inputs
open HalfCube

end Inputs

namespace HalfCube
open Laplace Cut Surface
variable {p : Parameters} {n : ℕ}

theorem row_le (pair : Inputs.PairInequalities) (add : Inputs.AddBonds)
    (p : Parameters) (n : ℕ) :
    mesh n^3 * ∑ i : Box (size n), cubePair p n (size n) i (Geometry.center (size n)) ≤
      susceptibility p n 0 := by
  let f := Geometry.chart (r := size n) (0 : Torus n 0)
  have he (i : Box (size n)) : cubePair p n (size n) i (Geometry.center (size n)) ≤
      base p n 0 0 (f i) := by
    have h := embed_free add p (0 : Torus n 0) (extent_eq n).le (Geometry.center _) i
    rw [at_center] at h
    exact (pair_symm _ _ _ _ _).trans_le h
  have hn (i : Torus n 0) : 0 ≤ base p n 0 0 i :=
    pair.positive _ _ _ _ (bonds_symm _) (bonds_nonneg _) (mul_pos p.positive
      (pow_pos (mesh_pos _) _)) _ _
  unfold susceptibility
  simp_rw [← base_eq]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (mesh_pos n) _).le
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.sum_image (f := base p n 0 0) (show Function.Injective f from
    chart_inj _ (extent_eq n).le).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)

theorem uniform (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (hm : Inputs.InteriorMean p) (hb : ReferencePair.Bound p)
    (u : ℝ) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ η : Pins (Geometry.cube (size n)), admissible n η →
      spinMean (pinned {p with field := u} n (Geometry.cube (size n)) η).toMeasure
        (Geometry.center (size n)) ≤ C := by
  obtain ⟨D,hD,hmean⟩ := hm
  obtain ⟨C,hC⟩ := hb.finite p.mass 0
  refine ⟨D + |C| * u,by positivity,?_⟩
  filter_upwards [hmean,hC] with n hm hn
  intro η hη
  let B := Geometry.cube (size n)
  let J := freeBonds n B
  let x := Geometry.center (size n)
  let h := PinOrder.source {p with field := 0} n B (plus n)
  let g := fun _ : ↥B => mesh n^3
  let r := Buffered.quad p n ↥B
  let l := Buffered.quartic p n ↥B
  let V := fun t => spinMean (shifted J h r l g t) x
  have hd (t : ℝ) (_ : |t| ≤ |u|) : ∃ d, HasDerivAt V d t ∧ |d| ≤ |C| := by
    refine ⟨_,coordinate_deriv J h r l g (Buffered.qpos p n) t x,?_⟩
    have hh := spin.covariance _ J _ _ (p.bare n) (mesh_pos n) p.positive
      (cube_bonds_symm _ _) (cube_bonds_nn _ _) (Affine.move h g t)
    have h0 : 0 ≤ row (shifted J h r l g t) g x :=
      row_nn (fun i j => (hh i j).1) (fun _ => (pow_pos (mesh_pos n) _).le) x
    rw [abs_of_nonneg h0]
    refine le_trans ?_ ((row_le pair add p n).trans (le_trans hn (le_abs_self C)))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i x).2 (pow_pos (mesh_pos n) _).le
  have hv := increment hd
  rw [abs_of_nonneg hu] at hv
  have he (t : ℝ) : Affine.move h g t = PinOrder.source {p with field := t} n B (plus n) := by
    funext i
    unfold Affine.move h g PinOrder.source
    dsimp only
    ring
  have h0 : V 0 ≤ D := by
    unfold V shifted; rw [he]; exact hm
  have h1 : spinMean (pinned {p with field := u} n B η).toMeasure x ≤ V u := by
    unfold V shifted; rw [he]
    exact (spin.finite _ J _ _ (p.bare n) (mesh_pos n) p.positive (cube_bonds_symm _ _)
      (cube_bonds_nn _ _)).association _ _
      (PinOrder.source_monotone {p with field := u} n B (show η ≤ plus n from
        fun j => (abs_le.mp (hη j)).2)) x
  exact h1.trans (by linarith only [h0, (abs_le.mp hv).2])

end HalfCube

end QuarticField
end
