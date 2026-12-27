-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Deficit
public import QuarticField.Exits

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Finset Real

variable {n s : ℕ}

def rowCost (B E : ℝ) := 2*(4*B*E)
def momentCost (p : Parameters) (s : ℕ) (C B E : ℝ) :=
  2*(4*B*(3*((side s : ℝ)/2)^2) + (6 + jumpCost s p.coupling C))*E

/-- The row of Lemma 4.3 and distance moment of Lemma 9.2 on the
zero-field torus with a nonuniform mass on a separating set, given the
pair bounds and geometric estimates below. -/
theorem Layer.estimates (spin : Inputs.PairInequalities) (exit : Inputs.SimonLieb)
    (skel : Inputs.FirstSkeleton) {p : Parameters} {m ρ : Torus n s → ℝ}
    {k C c D U A : ℝ} (h : Layer m ρ c D) (hg : PairControl p n s C)
    (hu : 0 ≤ U) (ha : 0 ≤ A) (hk : 1 ≤ k)
    (collar : ∀ u, (∑ x, weight ρ x * dirichlet p m x u) ≤ U * ρ u)
    (coarse : ∀ i, -(A / ρ i * mesh n ^ 3) ≤ torusPotential p m k i)
    (large : rowCost (max A (fineCost p s C D)) (exitCost c U) ≤ √k)
    (z : Torus n s) (hz : m z ≠ 0) :
    let B := max A (fineCost p s C D)
    let E := exitCost c U
    row m (torusPair p m k) z ≤ 1/k + rowCost B E * √k / k^2 ∧
    k * (∑ i, m i * torusPair p m k z i * distance i z ^ 2) ≤
      momentCost p s C B E * k ^ (-(2/3 : ℝ)) := by
  have hx := torus_exit spin exit p m ρ k h.pos hu h.mesh_le h.upper h.lower h.edge collar z hz
  have hc := h.pos
  have he : 0 ≤ exitCost c U := by unfold exitCost; positivity
  have hb := ha.trans (le_max_left A (fineCost p s C D))
  have hk0 := zero_le_one.trans hk
  have hn := mesh_pos n
  refine torus_moment skel spin p h.nonneg h.positive h.upper hk hg.nn hb he large
    (hg.bound_k spin h.nonneg hk0) ?_ ?_ z hx
  · intro i
    refine le_trans (neg_le_neg ?_) (coarse i)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (h.positive i).le) (by positivity)
  · intro i
    refine le_trans (neg_le_neg ?_) (h.fine spin hg hk i)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0) (by positivity)) (by positivity)

/-- The order of the quantifiers allows a mesh threshold depending on k.
No lower bound on the size of the surface is needed. -/
theorem uniform_rows (spin : Inputs.PairInequalities) (exit : Inputs.SimonLieb)
    (skel : Inputs.FirstSkeleton) (p : Parameters) (s : ℕ)
    (m ρ : ∀ n, Torus n s → ℝ) (C c D U A : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hu : 0 ≤ U) (ha : 0 ≤ A)
    (hg : ∀ᶠ n in atTop, PairControl p n s C)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (collar : ∀ᶠ n in atTop, ∀ u,
      (∑ x, weight (ρ n) x * dirichlet p (m n) x u) ≤ U * ρ n u)
    (coarse : ∀ k : ℝ, 1 ≤ k → ∀ᶠ n in atTop, ∀ i,
      -(A / ρ n i * mesh n ^ 3) ≤ torusPotential p (m n) k i) :
    ∃ k₀ M N : ℝ, 0 < k₀ ∧ 0 < M ∧ 0 < N ∧ ∀ k ≥ k₀, ∀ᶠ n in atTop,
      ∀ z : Torus n s, m n z ≠ 0 →
        row (m n) (torusPair p (m n) k) z ≤ 1/k + M * √k / k^2 ∧
        k * (∑ i, m n i * torusPair p (m n) k z i * distance i z ^ 2) ≤
          N * k ^ (-(2/3 : ℝ)) := by
  let B := max A (fineCost p s C D)
  let E := exitCost c U
  let M := rowCost B E
  let N := momentCost p s C B E
  have hb : 0 ≤ B := ha.trans (le_max_left _ _)
  have he : 0 < E := by unfold E exitCost; positivity
  have hn : 0 < N := by unfold N momentCost jumpCost; positivity
  refine ⟨max 1 (M^2), max 1 M, N, by positivity, by positivity, hn, ?_⟩
  intro k hk
  have hk1 := (le_max_left _ _).trans hk
  have hlarge : M ≤ √k := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hk)
  filter_upwards [hg, geom, collar, coarse k hk1] with n hg' h hcol hcoarse
  intro z hz
  obtain ⟨hrow, hm⟩ := h.estimates spin exit skel hg' hu ha hk1 hcol hcoarse hlarge z hz
  exact ⟨hrow.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 M) (sqrt_nonneg k)) (sq_nonneg _))), hm⟩

end Surface

end QuarticField
end
