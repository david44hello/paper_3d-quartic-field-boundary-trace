-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Fourier
public import QuarticField.Inputs.Spin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Free
open Real

theorem bound (n : ℕ) (x : Site) : |green n x| ≤ green n 0 := by
  rw [integral_form, integral_form, abs_mul, abs_of_pos (scale_pos n)]
  apply mul_le_mul_of_nonneg_left _ (scale_pos n).le
  refine abs_integral_le_integral_abs.trans
    (integral_mono (mode_integrable n x).abs (mode_integrable n 0) ?_)
  intro θ
  change |mode n x θ| ≤ mode n 0 θ
  simp only [mode, abs_div, abs_of_pos (symbol_pos n θ), show wave 0 θ = 0 by simp [wave], cos_zero]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (symbol_pos n θ).le

/-- The maximum principle on the infinite lattice uses an infimum,
without assuming that the kernel attains its minimum. -/
theorem nonnegative (n : ℕ) (x : Site) : 0 ≤ green n x := by
  let L := sInf (Set.range (green n))
  have hbd : BddBelow (Set.range (green n)) := by
    refine ⟨-green n 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (bound n y)).1
  have hl (y : Site) : L ≤ green n y := csInf_le hbd (mem_range_self y)
  have ha := mesh_pos n
  have hpos : 0 < mesh n ^ 2 + 6 := by positivity
  have he : 6*L / (mesh n ^ 2 + 6) ≤ L := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    rw [div_le_iff₀' hpos, equation]
    refine le_add_of_nonneg_of_le (by split <;> positivity) ?_
    calc
      _ = ∑ _i : Fin 3, (L+L) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => add_le_add (hl _) (hl _)
  have h₀ := (div_le_iff₀ hpos).mp he
  have h : 0 ≤ L := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos ha 2)
    linarith only [h₀]
  exact h.trans (hl x)

theorem green_bounds : Cut.GreenBounds := by
  let M := ((2*π)⁻¹)^3 * ∫ θ in zone, majorant θ
  exact ⟨M, (mul_nonneg (mesh_pos 0).le (nonnegative 0 0)).trans (diagonal_uniform 0),
    Eventually.of_forall fun n => ⟨nonnegative n, diagonal_uniform n⟩⟩

/-- Lemma 2.1 for every placement of admissible pins and physical fields
bounded by the inverse squared mesh. The only inputs are the published
Griffiths and signed-field covariance inequalities. -/
theorem lemma_2_1 (p : Parameters) (h : Inputs.SpinInequalities) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ (R : Type) [Ring R] (F P : Finset (Fin 3 → R)), Disjoint F P →
      ∀ (g : ↥F → ℝ) (η : ↥P → ℝ), (∀ i, |g i| ≤ (mesh n ^ 2)⁻¹) →
      (∀ j, |η j| ≤ (mesh n)⁻¹) →
      Cut.Cost (Cut.conditionalVolume p n F P g η) (mesh n) c :=
  Inputs.cost_of_cut p green_bounds h

/-- To control sums on arbitrary finite sets, fix the cardinality and
take a supremum over sets of that size. Every translated set still has
that cardinality, and the source contributes at most 1/a once. -/
theorem partial_sum (n : ℕ) (F : Finset Site) :
    ∑ x ∈ F, green n x ≤ (mesh n)⁻¹ / mesh n ^ 2 := by
  let mass (S : Finset Site) := ∑ x ∈ S, green n x
  let T := {s : ℝ | ∃ S : Finset Site, S.card = F.card ∧ mass S = s}
  let u := sSup T
  have hb : BddAbove T := by
    refine ⟨(F.card : ℝ) * green n 0, ?_⟩
    rintro _ ⟨S, hc, rfl⟩
    have h := Finset.sum_le_sum (s := S) fun x _ => (le_abs_self _).trans (bound n x)
    simpa only [Finset.sum_const, hc, nsmul_eq_mul] using h
  have hF : mass F ∈ T := ⟨F, rfl, rfl⟩
  have ha := mesh_pos n
  have hd : 0 < mesh n ^ 2 + 6 := by positivity
  have hs : u ≤ ((mesh n)⁻¹ + 6*u) / (mesh n ^ 2 + 6) := by
    refine csSup_le ⟨_, hF⟩ ?_
    rintro _ ⟨S, hc, rfl⟩
    have hshift (i : Fin 3) (k : ℤ) : ∑ x ∈ S, green n (shift x i k) ≤ u := by
      let e := (Equiv.addRight (Pi.single i k : Site)).toEmbedding
      have he : mass (S.map e) ∈ T := ⟨S.map e, by rw [Finset.card_map,hc], rfl⟩
      have hh := le_csSup hb he
      unfold mass at hh
      rw [Finset.sum_map] at hh
      exact hh
    rw [le_div_iff₀' hd]
    unfold mass
    rw [Finset.mul_sum]
    simp_rw [equation]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := Finset.univ)]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_ite_eq']
      split <;> simp [ha.le]
    calc
      _ ≤ ∑ _i : Fin 3, (u+u) := Finset.sum_le_sum fun i _ => by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hshift _ _) (hshift _ _)
      _ = 6*u := by simp; ring
  refine (le_csSup hb hF).trans ((le_div_iff₀ (pow_pos ha 2)).mpr ?_)
  linarith only [(le_div_iff₀ hd).mp hs]

theorem green_summable (n : ℕ) : Summable (green n) :=
  summable_of_sum_le (fun x => nonnegative n x) (partial_sum n)

theorem cube_summable (n : ℕ) : Summable (fun x => green n x ^ 3) := by
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (nonnegative n x) _)
    ?_ ((green_summable n).mul_left (green n 0 ^ 2))
  intro x
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (nonnegative n x) ((le_abs_self _).trans (bound n x)) _) (nonnegative n x)

/-- The lattice integral of the free kernel is exactly one, with the
same normalization as the susceptibility in Section 1. -/
theorem green_mass (n : ℕ) : mesh n ^ 3 * (∑' x, green n x) = 1 := by
  let T (x : Site) := if x = 0 then (mesh n)⁻¹ else 0
  let N (i : Fin 3) (x : Site) := green n (shift x i 1) + green n (shift x i (-1))
  have hs : Summable T := summable_of_ne_finset_zero (s := {0}) fun x hx => by
    simp at hx; simp [T,hx]
  have ha := mesh_pos n
  have hsum : Summable (fun x => ∑ i, N i x) := by
    refine Summable.of_nonneg_of_le (fun x => Finset.sum_nonneg fun i _ =>
      add_nonneg (nonnegative n _) (nonnegative n _)) ?_ ((green_summable n).mul_left (mesh n^2+6))
    intro x
    rw [equation]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have shift_sum (i : Fin 3) (k : ℤ) : Summable (fun x => green n (shift x i k)) :=
    (Equiv.addRight (Pi.single i k : Site)).summable_iff.mpr (green_summable n)
  have sum_eq (i : Fin 3) (k : ℤ) : (∑' x, green n (shift x i k)) = ∑' x, green n x :=
    (Equiv.addRight (Pi.single i k : Site)).tsum_eq (green n)
  have hu (i : Fin 3) : (∑' x, N i x) = (∑' x, green n x) + ∑' x, green n x :=
    ((shift_sum i 1).tsum_add (shift_sum i (-1))).trans (congrArg₂ (· + ·) (sum_eq _ _) (sum_eq _ _))
  have H : (mesh n^2 + 6) * (∑' x, green n x) =
      (∑' x, T x) + ∑ i, ∑' x, N i x := by
    rw [← (green_summable n).tsum_mul_left, ← Summable.tsum_finsetSum
      (f := N) (fun i _ => (shift_sum i 1).add (shift_sum i (-1))), ← hs.tsum_add hsum]
    exact tsum_congr (equation n)
  have ht : (∑' x, T x) = (mesh n)⁻¹ := by
    rw [tsum_eq_single (0:Site) (fun x hx => by simp [T,hx])]
    simp [T]
  simp only [ht, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  push_cast at H
  have hv : mesh n ^ 2 * (∑' x, green n x) = (mesh n)⁻¹ := by linarith
  rw [show (3:ℕ) = 1+2 from rfl, pow_add, pow_one, mul_assoc, hv, mul_inv_cancel₀ ha.ne']

end Free

end QuarticField
end
