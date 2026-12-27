-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Laplace
open QuarticField.Affine Cut
variable {p : Parameters} {n s : ℕ}

theorem signed_field (spin : Inputs.SpinInequalities) (ghs : Inputs.GHS p)
    {g : Torus n s → ℝ} (hg : ∀ i, g i ∈ Icc 0 (mesh n^3))
    {t C : ℝ} (hu : p.field ≠ 0) (ht : |t| ≤ |p.field|/2) (j : Torus n s)
    (hm : spinMean (fieldLaw p n s (constant n s (3*|p.field|/2))) j ≤ C) :
    row (fieldLaw p n s (move (constant n s p.field) g t)) g j ≤ C/(|p.field|/2) := by
  have ha := abs_pos.mpr hu
  have he (i) : |t * g i| ≤ mesh n^3 * (|p.field|/2) := by
    rw [abs_mul,abs_of_nonneg (hg i).1,mul_comm]
    exact mul_le_mul (hg i).2 ht (abs_nonneg _) (pow_pos (mesh_pos n) _).le
  let q := move (constant n s p.field) g t
  rcases lt_or_gt_of_ne hu with hn|hp
  · have hlo (i) : mesh n^3*(|p.field|/2) ≤ (-q) i := by
      have hi := (abs_le.mp (he i)).2
      simp only [q,move,constant,Pi.neg_apply,abs_of_neg hn] at hi ⊢
      linarith only [hi]
    have hhi : -q ≤ constant n s (3*|p.field|/2) := by
      intro i
      have hi := (abs_le.mp (he i)).1
      simp only [q,move,constant,Pi.neg_apply,abs_of_neg hn] at hi ⊢
      linarith only [hi]
    have h := positive_field spin ghs (half_pos ha) hlo hhi (fun i => (hg i).2) j hm
    unfold row fieldLaw at h
    simp_rw [reversal _ _ _ (mesh_pos n) p.positive] at h
    exact h
  · have hlo (i) : mesh n^3*(|p.field|/2) ≤ q i := by
      have hi := (abs_le.mp (he i)).1
      simp only [q,move,constant,abs_of_pos hp] at hi ⊢
      linarith only [hi]
    have hhi : q ≤ constant n s (3*|p.field|/2) := by
      intro i
      have hi := (abs_le.mp (he i)).2
      simp only [q,move,constant,abs_of_pos hp] at hi ⊢
      linarith only [hi]
    exact positive_field spin ghs (half_pos ha) hlo hhi (fun i => (hg i).2) j hm

/-- Uniform bound on the directional derivative of every mean, on
every torus and for any nonnegative selection of sites. -/
def ResponseBound (p : Parameters) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ s, ∀ g : Torus n s → ℝ,
    (∀ i, g i ∈ Icc 0 (mesh n^3)) → ∀ t : ℝ, |t| ≤ δ →
      ∀ j, row (fieldLaw p n s (move (constant n s p.field) g t)) g j ∈ Icc 0 B

theorem susceptibility_response (spin : Inputs.SpinInequalities) (hs : UniformSusceptibility p) :
    ResponseBound p := by
  obtain ⟨C,hc⟩ := hs
  refine ⟨1,max C 0,one_pos,le_max_right _ _,?_⟩
  filter_upwards [hc] with n hn
  intro s g hg t _ j
  exact ⟨row_nn (positive spin _ _) (fun i => (hg i).1) j,
    (chi_bound spin p _ (fun i => (hg i).2) j).trans ((hn s).trans (le_max_left _ _))⟩

theorem nonzero_response (spin : Inputs.SpinInequalities) (ghs : Inputs.GHS p)
    (hm : UniformMean p) (hu : p.field ≠ 0) : ResponseBound p := by
  have hh := half_pos (abs_pos.mpr hu)
  obtain ⟨C,hC,hmean⟩ := hm (3*|p.field|/2) (by positivity)
  refine ⟨|p.field|/2,C/(|p.field|/2),hh,div_nonneg hC hh.le,?_⟩
  filter_upwards [hmean] with n hn
  intro s g hg t ht j
  exact ⟨row_nn (positive spin _ _) (fun i => (hg i).1) j,
    signed_field spin ghs hg hu ht j (hn s j)⟩

end Laplace

end QuarticField
end
