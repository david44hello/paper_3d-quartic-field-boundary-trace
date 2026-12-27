-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Laplace
public import QuarticField.Inputs.Spin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Laplace
open QuarticField.Affine LatticeGibbs.Quartic Cut MvPolynomial
variable {I : Type} [Fintype I]

def cov (μ : Measure (I → ℝ)) (i j : I) :=
  (∫ φ, φ i * φ j ∂μ) - spinMean μ i * spinMean μ j

def row (μ : Measure (I → ℝ)) (g : I → ℝ) (j : I) :=
  ∑ i, g i * cov μ i j

theorem row_mono {μ : Measure (I → ℝ)} (hc : ∀ i j, 0 ≤ cov μ i j)
    {f g : I → ℝ} (h : f ≤ g) (j : I) :
    row μ f j ≤ row μ g j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hc i j)

theorem row_nn {μ : Measure (I → ℝ)} (hc : ∀ i j, 0 ≤ cov μ i j)
    {g : I → ℝ} (hg : 0 ≤ g) (j : I) :
    0 ≤ row μ g j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hg i) (hc i j)

theorem row_scale (μ : Measure (I → ℝ)) (a : ℝ) (g : I → ℝ) (j : I) :
    row μ (fun i => a * g i) j = a * row μ g j := by
  simp only [row,Finset.mul_sum,mul_assoc]

variable (J : I → I → ℝ) (h r l g : I → ℝ)

theorem coordinate_deriv (hl : ∀ i, 0 < l i) (t : ℝ) (j : I) :
    HasDerivAt (fun u => spinMean (shifted J h r l g u) j)
      (row (shifted J h r l g t) g j) t := by
  have h := Affine.sum_response J h r l g 0 hl (X j) t g X
    (fun φ => by simp only [slope_eq,eval_X,M])
  simpa only [Affine.law,stationary,eval_X,shifted,spinMean,row,cov] using h

theorem average_deriv (hl : ∀ i, 0 < l i) (t : ℝ) :
    HasDerivAt (average J h r l g)
      (∑ j, g j * row (shifted J h r l g t) g j) t := by
  have he : average J h r l g =
      fun u => ∑ j, g j * spinMean (shifted J h r l g u) j := by
    funext u
    have hi (j : I) (_ : j ∈ Finset.univ) :
        Integrable (fun φ => g j * φ j) (shifted J h r l g u) := by
      simpa only [eval_X, shifted] using
        (integrable_eval J (move h g u) r l hl (X j)).const_mul (g j)
    simp only [average,M,integral_finsetSum _ hi,integral_const_mul,spinMean]
  rw [he]
  exact HasDerivAt.fun_sum (fun j _ => (coordinate_deriv J h r l g hl t j).const_mul (g j))

theorem variance_bound (hl : ∀ i, 0 < l i) (hg : 0 ≤ g) (t : ℝ) {B : ℝ}
    (hrow : ∀ j, row (shifted J h r l g t) g j ∈ Set.Icc 0 B) :
    ∃ d, HasDerivAt (average J h r l g) d t ∧ |d| ≤ (∑ i, g i) * B := by
  refine ⟨_,average_deriv J h r l g hl t,?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hg j) (hrow j).1),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j).2 (hg j)

theorem reversal (J : I → I → ℝ) (h : I → ℝ) {a l : ℝ} (b : ℝ)
    (ha : 0 < a) (hl : 0 < l) (i j : I) :
    cov (volumeLaw J (-h) a l b) i j = cov (volumeLaw J h a l b) i j := by
  rw [cov,cov,flip_mean J h b ha hl,flip_mean J h b ha hl,neg_mul_neg]
  have ht := flip_expect J h b ha hl (fun φ => φ i * φ j)
  simpa only [Pi.neg_apply,neg_mul_neg] using congrArg
    (fun x => x - spinMean (volumeLaw J h a l b) i * spinMean (volumeLaw J h a l b) j) ht.symm

end Laplace

end QuarticField
end
