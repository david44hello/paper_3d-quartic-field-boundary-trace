-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CubePair

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry

theorem diagonal_deficit (spin : Inputs.PairInequalities) (add : Inputs.AddBonds)
    {p : Parameters} (small : Inputs.SmallCubes p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (s : ℕ) (m ρ : Torus n s → ℝ) (c D : ℝ),
      Layer m ρ c D → ∀ (k : ℝ) (x : Torus n s),
        green n 0 - torusPair p m k x x ≤ B / ρ x := by
  obtain ⟨δ,K,hδ,hK,hj⟩ := small
  obtain ⟨M,hM,hg⟩ := Free.green_bounds
  let ε := min (1/16 : ℝ) (δ/2)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/16 := min_le_left _ _
  have heδ : ε ≤ δ/2 := min_le_right _ _
  refine ⟨max (M/ε) (K/ε), by positivity, ?_⟩
  filter_upwards [hg] with n hn
  intro s m ρ c D layer k x
  have hp := (layer.positive x)
  rcases le_total (ε*ρ x) (mesh n) with h|h
  · exact (near_diagonal spin p k x hn.2 he hp h).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  refine (far_diagonal add layer k x he he' hK h ?_).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  intro r hr
  have hn' := mesh_pos n
  have hz : radius (center r).val = 0 := by simp [Geometry.center, radius]
  have ht : mesh n * (radius (center r).val : ℝ) ≤ extent n r / 2 := by
    rw [hz, Nat.cast_zero, mul_zero]
    unfold extent
    positivity
  exact hj n r (by linarith) (center r) ht

def coarseCost (p : Parameters) (s : ℕ) (C B : ℝ) :=
  |1+p.mass| + 12*p.coupling*B + 96*p.coupling^2*cubicCost s C

theorem coarse (spin : Inputs.PairInequalities) (add : Inputs.AddBonds)
    {p : Parameters} (small : Inputs.SmallCubes p) {s : ℕ} {C c D : ℝ}
    {m ρ : ∀ n, Torus n s → ℝ} (hc : 0 ≤ C)
    (hg : ∀ᶠ n in atTop, PairControl p n s C)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ k : ℝ, 0 ≤ k → ∀ i,
      -(A / ρ n i * mesh n ^ 3) ≤ torusPotential p (m n) k i := by
  obtain ⟨B,hB,h⟩ := diagonal_deficit spin add small
  have hl := p.positive
  refine ⟨coarseCost p s C B, by unfold coarseCost cubicCost; positivity, ?_⟩
  filter_upwards [h, hg, geom] with n hn hg' geom'
  intro k hk i
  have hρ := geom'.positive i
  have ha := mesh_pos n
  refine le_trans ?_ (potential_lower spin hg' geom'.nonneg hk (m := m n) i
    (hn s _ _ _ _ geom' k i))
  rw [← neg_mul, mul_comm _ (mesh n ^ 3)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ha _).le
  have hz := mul_le_mul_of_nonneg_left (geom'.upper i)
    (show 0 ≤ |1+p.mass| + 96*p.coupling^2*cubicCost s C by unfold cubicCost; positivity)
  have ht := mul_le_mul_of_nonneg_right (neg_le_abs (1+p.mass)) hρ.le
  unfold coarseCost
  field_simp
  linarith only [hz, ht]

/-- Both estimates without a separate assumption of the coarse potential.
The remaining hypotheses specific to this paper are the geometry, the
unpenalized pair bound, and the collar estimate on the zero-pinned law. -/
theorem rows_from_collar (spin : Inputs.PairInequalities) (exit : Inputs.SimonLieb)
    (skel : Inputs.FirstSkeleton) (add : Inputs.AddBonds) {p : Parameters}
    (small : Inputs.SmallCubes p) {s : ℕ} {m ρ : ∀ n, Torus n s → ℝ}
    {C c D U : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hu : 0 ≤ U)
    (hg : ∀ᶠ n in atTop, PairControl p n s C)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (collar : ∀ᶠ n in atTop, ∀ u,
      (∑ x, weight (ρ n) x * dirichlet p (m n) x u) ≤ U * ρ n u) :
    ∃ k₀ M N : ℝ, 0 < k₀ ∧ 0 < M ∧ 0 < N ∧ ∀ k ≥ k₀, ∀ᶠ n in atTop,
      ∀ z : Torus n s, m n z ≠ 0 →
        row (m n) (torusPair p (m n) k) z ≤ 1/k + M * Real.sqrt k / k^2 ∧
        k * (∑ i, m n i * torusPair p (m n) k z i * distance i z ^ 2) ≤
          N * k ^ (-(2/3 : ℝ)) := by
  obtain ⟨A,ha,h⟩ := coarse spin add small hC hg geom
  refine uniform_rows spin exit skel p s m ρ C c D U A hc hC hu ha hg geom collar ?_
  intro k hk
  filter_upwards [h] with n hn using hn k (zero_le_one.trans hk)

end Surface

end QuarticField
end
