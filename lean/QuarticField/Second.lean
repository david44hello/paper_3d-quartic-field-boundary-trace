-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.MeanBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut
open LatticeGibbs.Quartic

def secondConstant (l C : ℝ) := max 1 ((1+C)/(4*l))

theorem constant_pos (l C : ℝ) : 0 < secondConstant l C :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem scale_second {a l b C B : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
    (hc : 0 ≤ C) (hb : -C ≤ a*b) (hn : 0 ≤ B)
    (h : 4*(l*a^3)*B^2 ≤ 1 - a^3*b*B) :
    B ≤ secondConstant l C / (a * Real.sqrt a) := by
  let w := B * (a * Real.sqrt a)
  have h₁ : a^3 * B^2 = w^2 := by
    unfold w
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le]; ring
  have h₂ : a^2*B ≤ w := by
    have hroot : a ≤ Real.sqrt a := by
      rw [Real.le_sqrt ha.le ha.le]
      nlinarith
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hroot (mul_nonneg hn ha.le)]
  have h₃ : 4*l*w^2 ≤ 1 + C*w := by
    rw [← h₁]
    linarith only [h, mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg a) hn),
      mul_le_mul_of_nonneg_left h₂ hc]
  rw [le_div_iff₀ (by positivity)]
  change w ≤ max 1 ((1+C)/(4*l))
  rcases le_or_gt w 1 with hw | hw
  · exact le_max_of_le_left hw
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).mpr ?_)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans hw)
  linarith only [h₃,hw]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem max_second {J : V → V → ℝ} {a l b C : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l) (hc : 0 ≤ C) (hb : -C ≤ a*b)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (row : ∀ i, ∑ j, J i j ≤ 6*a) (x : V) :
    (∫ φ, φ x ^ 2 ∂volumeLaw J 0 a l b) ≤ secondConstant l C / (a * Real.sqrt a) := by
  let μ := volumeLaw J 0 a l b
  let M (i : V) := ∫ φ, φ i ^ 2 ∂μ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ M ⟨x, Finset.mem_univ _⟩
  let B := M i
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hp : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ fun _ => mul_pos hl (pow_pos ha _)
  have hint (j : V) (k : ℕ) : Integrable (fun φ => φ j ^ k) μ :=
    integrable_coord_pow _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _)) j k
  have pair (j : V) : (∫ φ, φ i * φ j ∂μ) ≤ B := by
    have hmix : Integrable (fun φ => φ i * φ j) μ :=
      integrable_pair _ _ _ _ (fun _ => mul_pos hl (pow_pos ha _)) i j
    have hsum : Integrable (fun φ => φ i ^ 2 + φ j ^ 2) μ := (hint i 2).add (hint j 2)
    have h := integral_mono (hmix.const_mul 2) hsum
      (show (fun φ : V → ℝ => 2*(φ i * φ j)) ≤ fun φ => φ i ^ 2 + φ j ^ 2 from
        fun φ => by nlinarith [sq_nonneg (φ i - φ j)])
    rw [integral_const_mul, integral_add (hint i _) (hint j _)] at h
    change 2 * _ ≤ B + M j at h
    linarith only [h, show M j ≤ B from hi j (Finset.mem_univ _)]
  have hf : B^2 ≤ ∫ φ, φ i ^ 4 ∂μ := by
    have h := integral_mono (((hint i 2).const_mul (2*B)).sub' (integrable_const (B^2)))
      (hint i 4) (show (fun φ : V → ℝ => 2*B * φ i ^ 2 - B^2) ≤
        (fun φ => φ i ^ 4) from fun φ => by nlinarith [sq_nonneg (φ i ^ 2 - B)])
    rw [integral_sub ((hint i 2).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    change 2*B*B - B^2 ≤ _ at h
    linarith
  have hr : (∑ j, J i j * (∫ φ, φ i * φ j ∂μ)) ≤ 6*a*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (row i) hB)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pair j) (nn i j)
  have heq := moment_recursion J 0 (fun _ => 6*a+a^3*b) (fun _ => l*a^3) sym
    (fun _ => mul_pos hl (pow_pos ha 3)) i 0
  change 4*(l*a^3)*(∫ φ, φ i ^ (0+4) ∂μ) =
    (((0:ℕ):ℝ) + 1) * (∫ φ, φ i ^ 0 ∂μ) + (0 : V → ℝ) i * (∫ φ, φ i ^ (0+1) ∂μ)
      - (6*a+a^3*b)*(∫ φ, φ i ^ (0+2) ∂μ) + ∑ j, J i j * ∫ φ, φ i ^ (0+1) * φ j ∂μ at heq
  norm_num at heq
  refine (hi x (Finset.mem_univ _)).trans (scale_second ha ha1 hl hc hb hB ?_)
  unfold B M at *
  linarith only [heq, hr, mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(l*a^3))]

end Cut

end QuarticField
end
