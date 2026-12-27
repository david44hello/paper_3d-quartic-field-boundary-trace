-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Rows
public import QuarticField.CubeChart

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open QuarticField.Geometry

namespace Surface
variable {n s r : ℕ}

def cubePenalty (p : Parameters) (m : Torus n s → ℝ) (k : ℝ) (x : Torus n s) (r : ℕ) :=
  penalized (Cut.freeBonds n (Geometry.cube r)) (fun _ => diagonal p n)
    (p.coupling * mesh n ^ 3) (fun w => m (Geometry.chart x w)) k

theorem cube_bonds_nn (n r : ℕ) (u v : Box r) : 0 ≤ Cut.freeBonds n (Geometry.cube r) u v :=
  Cut.bonds_nonneg n _ _

theorem cube_bonds_symm (n r : ℕ) (u v : Box r) :
    Cut.freeBonds n (Geometry.cube r) u v = Cut.freeBonds n (Geometry.cube r) v u :=
  Cut.bonds_symm n _ _

theorem cube_unpenalized (p : Parameters) (m : Torus n s → ℝ) (k : ℝ) (x : Torus n s)
    (h : ∀ w : Box r, m (Geometry.chart x w) = 0) :
    cubePenalty p m k x r = cubePair p n r := by
  unfold cubePenalty penalized cubePair
  simp only [h, mul_zero, add_zero]

end Surface
namespace Inputs
open Surface

end Inputs

namespace Surface

variable {n s r : ℕ}

theorem embed_pair (add : Inputs.AddBonds) (p : Parameters) (m : Torus n s → ℝ)
    (k : ℝ) (x : Torus n s) (h : extent n r ≤ 1/2) (u v : Box r) :
    cubePenalty p m k x r u v ≤ torusPair p m k (Geometry.chart x u) (Geometry.chart x v) := by
  exact add (Box r) (Torus n s) (Geometry.chart x) (Cut.freeBonds n (Geometry.cube r))
    (interaction n adj) (fun i => diagonal p n + k*m i) (p.coupling * mesh n ^ 3)
    (chart_inj x h) (mul_pos p.positive (pow_pos (mesh_pos _) _))
    (cube_bonds_symm _ _) (Cut.bonds_symm n) (cube_bonds_nn _ _) (Cut.bonds_nonneg n)
    (chart_bonds x) u v

theorem embed_free (add : Inputs.AddBonds) (p : Parameters) (x : Torus n s)
    (h : extent n r ≤ 1/2) (u v : Box r) :
    cubePair p n r u v ≤ base p n s (Geometry.chart x u) (Geometry.chart x v) := by
  exact add (Box r) (Torus n s) (Geometry.chart x) (Cut.freeBonds n (Geometry.cube r))
    (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
    (chart_inj x h) (mul_pos p.positive (pow_pos (mesh_pos _) _))
    (cube_bonds_symm _ _) (Cut.bonds_symm n) (cube_bonds_nn _ _) (Cut.bonds_nonneg n)
    (chart_bonds x) u v

theorem Layer.avoids {m ρ : Torus n s → ℝ} {c D : ℝ} (h : Layer m ρ c D)
    (x : Torus n s) (hr : extent n r ≤ ρ x / 8) (w : Box r) :
    m (Geometry.chart x w) = 0 := by
  have hd := chart_near x (show extent n r ≤ 1/2 by linarith [h.upper x]) w
  by_contra hz
  linarith only [hd, hr, h.sep x _ hz, h.positive x]

theorem near_diagonal (spin : Inputs.PairInequalities) (p : Parameters)
    {m : Torus n s → ℝ} (k : ℝ) (x : Torus n s)
    {M ε ρ : ℝ} (hg : mesh n * green n 0 ≤ M) (he : 0 < ε) (hp : 0 < ρ)
    (h : ε * ρ ≤ mesh n) :
    green n 0 - torusPair p m k x x ≤ (M / ε) / ρ := by
  rw [le_div_iff₀ hp, le_div_iff₀ he]
  linarith only [hg, mul_le_mul_of_nonneg_right h (Free.nonnegative n 0),
    mul_nonneg (torus_nn spin p m k x x) (mul_pos he hp).le]

theorem far_diagonal (add : Inputs.AddBonds) {p : Parameters}
    {m ρ : Torus n s → ℝ} {c D : ℝ} (h : Layer m ρ c D)
    (k : ℝ) (x : Torus n s) {K ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/16)
    (hK : 0 ≤ K) (hs : mesh n ≤ ε * ρ x)
    (hj : ∀ r, extent n r ≤ 2*ε → green n 0 - cubePair p n r (center r) (center r) ≤
      K / extent n r) :
    green n 0 - torusPair p m k x x ≤ (K / ε) / ρ x := by
  obtain ⟨r, hmin, hmax⟩ := choose_extent hs
  have hρ := h.positive x
  have hr : extent n r ≤ ρ x/8 := by
    linarith only [hmax, mul_le_mul_of_nonneg_right he' hρ.le]
  have hext : extent n r ≤ 2*ε := by
    linarith only [hmax, mul_le_mul_of_nonneg_left (h.upper x) he.le]
  have ht := embed_pair add p m k x (show extent n r ≤ 1/2 by linarith) (center r) (center r)
  rw [cube_unpenalized p m k x (h.avoids x hr), at_center] at ht
  rw [div_div]
  exact (sub_le_sub_left ht _).trans ((hj _ hext).trans
    (div_le_div_of_nonneg_left hK (mul_pos he hρ) hmin))

end Surface

end QuarticField
end
