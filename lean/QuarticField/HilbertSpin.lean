-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Definitions

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical RealInnerProductSpace
namespace QuarticField
namespace HilbertSpin

variable {Ω I H E : Type*} [MeasurableSpace Ω] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {φ : Ω → I → ℝ} {C δ : ℝ}

/-- Expand before integrating, so pair integrability suffices even for
a Hilbert space with no countable basis. -/
theorem second_moment_eq
    (hi : ∀ i j, Integrable (fun ω => φ ω i * φ ω j) μ) (v : I → H) :
    Integrable (fun ω => ‖∑ i, φ ω i • v i‖ ^ 2) μ ∧
    (∫ ω, ‖∑ i, φ ω i • v i‖ ^ 2 ∂μ) =
      ∑ i, ∑ j, (∫ ω, φ ω i * φ ω j ∂μ) * ⟪v i, v j⟫ := by
  have hm (i j : I) (_ : j ∈ Finset.univ) := (hi i j).mul_const ⟪v i, v j⟫
  have hr (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => ∑ j, φ ω i * φ ω j * ⟪v i, v j⟫) μ :=
    integrable_finsetSum _ (hm i)
  have he : (fun ω => ‖∑ i, φ ω i • v i‖ ^ 2) =
      fun ω => ∑ i, ∑ j, φ ω i * φ ω j * ⟪v i, v j⟫ := by
    funext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ hr, ?_⟩
  rw [integral_finsetSum _ hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hm i)]
  exact Finset.sum_congr rfl fun _ _ => integral_mul_const _ _

/-- Nonnegativity is required of the integrated pair products only.
The vector weights may point in arbitrary directions. -/
theorem second_moment
    (hi : ∀ i j, Integrable (fun ω => φ ω i * φ ω j) μ)
    (hn : ∀ i j, 0 ≤ ∫ ω, φ ω i * φ ω j ∂μ)
    (hc : (∑ i, ∑ j, ∫ ω, φ ω i * φ ω j ∂μ) ≤ C)
    (v : I → H) (hv : ∀ i, ‖v i‖ ≤ δ) :
    Integrable (fun ω => ‖∑ i, φ ω i • v i‖ ^ 2) μ ∧
    (∫ ω, ‖∑ i, φ ω i • v i‖ ^ 2 ∂μ) ≤ C * δ ^ 2 := by
  obtain ⟨hint, he⟩ := second_moment_eq hi v
  refine ⟨hint, he.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg δ)))⟩
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hn i j)
  rw [sq]
  exact (real_inner_le_norm (v i) (v j)).trans
    (mul_le_mul (hv i) (hv j) (norm_nonneg _) ((norm_nonneg _).trans (hv i)))

/-- The spin sum itself is square integrable for arbitrary normed
targets. Only the diagonal products are used here. -/
theorem sum_memLp (hφ : Measurable φ)
    (hi : ∀ i, Integrable (fun ω => φ ω i * φ ω i) μ) (v : I → E) :
    MemLp (fun ω => ∑ i, φ ω i • v i) 2 μ := by
  refine memLp_finsetSum (f := fun i ω => φ ω i • v i) _ fun i _ => ?_
  have hs : Continuous (fun a : ℝ => a • v i) := by fun_prop
  have hm : AEStronglyMeasurable (fun ω => φ ω i • v i) μ :=
    hs.comp_aestronglyMeasurable ((measurable_pi_apply i).comp hφ).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact (hi i).mul_const (‖v i‖ * ‖v i‖)

theorem integrable_sum [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hi : ∀ i j, Integrable (fun ω => φ ω i * φ ω j) μ) (v : I → E) :
    Integrable (fun ω => ∑ i, φ ω i • v i) μ :=
  (sum_memLp hφ (fun i => hi i i) v).integrable (by norm_num)

/-- Transport the weights to the inner product space, apply the pair
bound, and transport the resulting sum back to the original norm. -/
theorem second_moment_equiv (e : H ≃L[ℝ] E) (hφ : Measurable φ)
    (hi : ∀ i j, Integrable (fun ω => φ ω i * φ ω j) μ)
    (hn : ∀ i j, 0 ≤ ∫ ω, φ ω i * φ ω j ∂μ)
    (hc : (∑ i, ∑ j, ∫ ω, φ ω i * φ ω j ∂μ) ≤ C)
    (v : I → E) (hv : ∀ i, ‖v i‖ ≤ δ) :
    Integrable (fun ω => ‖∑ i, φ ω i • v i‖ ^ 2) μ ∧
    (∫ ω, ‖∑ i, φ ω i • v i‖ ^ 2 ∂μ) ≤
      C * δ ^ 2 * (‖e.toContinuousLinearMap‖ ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 2) := by
  let w (i : I) := e.symm (v i)
  have hw (i) : ‖w i‖ ≤ ‖e.symm.toContinuousLinearMap‖ * δ :=
    (e.symm.toContinuousLinearMap.le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
  obtain ⟨hiw, hbw⟩ := second_moment hi hn hc w hw
  have hm := sum_memLp hφ (fun i => hi i i) v
  have hiv := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine ⟨hiv, ?_⟩
  have step (ω) : ‖∑ i, φ ω i • v i‖ ^ 2 ≤
      ‖e.toContinuousLinearMap‖ ^ 2 * ‖∑ i, φ ω i • w i‖ ^ 2 := by
    have he : e (∑ i, φ ω i • w i) = ∑ i, φ ω i • v i := by
      simp only [map_sum, map_smul, w, ContinuousLinearEquiv.apply_symm_apply]
    rw [← he, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm _) _
  refine (integral_mono hiv (hiw.const_mul (‖e.toContinuousLinearMap‖ ^ 2)) step).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hbw (sq_nonneg _)).trans_eq (by ring)

end HilbertSpin
end QuarticField
end
