-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace PeriodicMass
open LatticeGibbs.Quartic Threshold

variable (p : Parameters) (s n : ℕ) (m : ℝ)

def average (φ : Torus n s → ℝ) := mesh n ^ 3 / (side s : ℝ)^3 * ∑ x, φ x

theorem neighbor_add (x y z : Torus n s) : adj (z+x) (z+y) ↔ adj x y := by
  simp only [adj, Pi.add_apply, add_assoc, add_sub_assoc, add_right_inj]

theorem translation (z : Torus n s) (F : (Torus n s → ℝ) → ℝ) :
    (∫ φ, F (fun i => φ (z+i)) ∂(torus p s n m).toMeasure) =
      ∫ φ, F φ ∂(torus p s n m).toMeasure := by
  have h : ∀ x y : Torus n s,
      interaction n adj (z+x) (z+y) = interaction n adj x y := by
    intro x y
    simp only [interaction, neighbor_add]
  exact integral_gibbsMeasure_perm (interaction n (@adj (ZMod (period n s)) _))
    (fun _ => mesh n ^ 3 * 0 + 0) (fun _ => diagonal {p with mass := m, field := 0} n)
    (fun _ => p.coupling * mesh n^3) (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3))
    (Equiv.addLeft z) h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) F

theorem row_invariant (i : Torus n s) :
    (∑ j, ∫ φ, φ i * φ j ∂(torus p s n m).toMeasure) =
    ∑ j, ∫ φ, φ 0 * φ j ∂(torus p s n m).toMeasure := by
  rw [← Equiv.sum_comp (Equiv.addLeft i)
    (fun j => ∫ φ, φ i * φ j ∂(torus p s n m).toMeasure)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Equiv.coe_addLeft, add_zero] using
    translation p s n m i (fun φ => φ 0 * φ j)

theorem sum_sq_expectation :
    (∫ φ, (∑ i, φ i)^2 ∂(torus p s n m).toMeasure) =
    (Fintype.card (Torus n s) : ℝ) * ∑ j, ∫ φ, φ 0 * φ j ∂(torus p s n m).toMeasure := by
  have hint (i j : Torus n s) :
      Integrable (fun φ => φ i * φ j) (torus p s n m).toMeasure :=
    integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i j
  have hrow (i : Torus n s) :
      Integrable (fun φ => ∑ j, φ i * φ j) (torus p s n m).toMeasure :=
    integrable_finsetSum _ (fun j _ => hint i j)
  conv_lhs =>
    simp only [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hrow i]
  have row (i : Torus n s) :
      (∫ φ, ∑ j, φ i * φ j ∂(torus p s n m).toMeasure) =
      ∑ j, ∫ φ, φ 0 * φ j ∂(torus p s n m).toMeasure := by
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    exact row_invariant p s n m i
  simp_rw [row]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- χ equals the physical volume times the second moment of the spatial mean. -/
theorem chi_eq :
    chi p m n s = (side s : ℝ)^3 *
      ∫ φ, (average s n φ)^2 ∂(torus p s n m).toMeasure := by
  have hs : 0 < (side s : ℝ) := by unfold side; positivity
  simp only [average, mul_pow]
  rw [integral_const_mul, sum_sq_expectation]
  change mesh n ^ 3 * (∑ j, ∫ φ, φ 0 * φ j ∂(torus p s n m).toMeasure) = _
  have he : (side s : ℝ)^3 * (mesh n ^ 3 / (side s : ℝ)^3)^2 *
      (Fintype.card (Torus n s) : ℝ) = mesh n ^ 3 := by
    field_simp
    nlinarith [congrArg (fun x => mesh n ^ 3 * x) (volume_eq s n)]
  rw [← mul_assoc, ← mul_assoc, he]

theorem nonneg : 0 ≤ chi p m n s := by
  rw [chi_eq]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- Uniform fourth moment of the spatial mean, at one fixed mass and side. -/
def fourth (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop,
    MemLp (fun φ => (average s k φ)^2) 2 (torus p s k a).toMeasure ∧
      (∫ φ, ((average s k φ)^2)^2 ∂(torus p s k a).toMeasure) ≤ C

theorem move_chi {d : ℕ → ℝ} {a : ℝ}
    (hs : diagonalBound p s a) (h4 : fourth p s a) (hd : Tendsto d atTop (𝓝 a)) :
    Tendsto (fun k => chi p (d k) k s - chi p a k s) atTop (𝓝 0) := by
  obtain ⟨_, h4⟩ := h4
  have ht := (move hs hd (fun k φ => (average s k φ)^2) h4).const_mul ((side s : ℝ)^3)
  rw [mul_zero] at ht
  simp_rw [chi_eq, ← mul_sub]
  exact ht

end PeriodicMass

end QuarticField
end
