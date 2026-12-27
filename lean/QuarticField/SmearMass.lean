-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CrossMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost

theorem fixed_support (f : Test) :
    ∃ r : ℕ, 0 < r ∧ ∀ n z, f (point n z) ≠ 0 → z ∈ cube n r := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport f) from f.hasCompactSupport).isBounded.subset_closedBall 0
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 R)
  have hr' : 0 < r := by exact_mod_cast (le_max_left 0 R).trans_lt hr
  refine ⟨r,hr',?_⟩
  intro n z hz
  have h := hR (subset_tsupport f hz)
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact (mem_cube hr' z).mpr (h.trans_lt ((le_max_right _ _).trans_lt hr))

theorem smear_mass (f : Test) (hf : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, ∀ (n : ℕ) (B : Finset Site), (∑ j : ↥B, mesh n ^ 3 * f (point n j.val)) ≤ C := by
  obtain ⟨r,_,hr⟩ := fixed_support f
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have h0 := (norm_nonneg _).trans (hM 0)
  refine ⟨(2*r : ℝ)^3*M,?_⟩
  intro n B
  have ha := mesh_pos n
  rw [Finset.sum_coe_sort B (fun z => mesh n^3 * f (point n z)), ← Finset.mul_sum]
  have hle : (∑ j ∈ B, f (point n j)) ≤ ∑ j ∈ cube n r, f (point n j) := by
    have heq : ∑ j ∈ B, f (point n j) = ∑ j ∈ B ∩ cube n r, f (point n j) := by
      symm
      refine Finset.sum_subset (Finset.inter_subset_left) fun j hj hn => ?_
      exact by_contra fun hz => hn (Finset.mem_inter.mpr ⟨hj,hr _ _ hz⟩)
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => hf _)
  have hb (z) (_ : z ∈ cube n r) : f (point n z) ≤ M :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM (point n z))
  refine (mul_le_mul_of_nonneg_left (hle.trans (Finset.sum_le_sum hb)) (pow_pos ha 3).le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h0
  exact (mul_le_mul_of_nonneg_left (cube_card_bound n r) (pow_pos ha 3).le).trans_eq
    (by rw [← mul_pow, mul_div_cancel₀ _ ha.ne'])

end BoundaryCost

end QuarticField
end
