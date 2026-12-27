-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.QuantitativePair
public import QuarticField.LatticeIntegral
public import QuarticField.SmearLimit
public import QuarticField.TiltIdentity
public import QuarticField.SignedEnergy
public import QuarticField.HilbertSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField
namespace CollarMoment
open PeriodicMass ReferencePair

variable {p : Parameters} {s R : ℕ} {Q : State} {f : Test}

private theorem sample_zero (hf : tsupport f ⊆ Metric.ball 0 (R : ℝ))
    (n : ℕ) (x : Site) (hx : x ∉ cube n R) : f (point n x) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
  have hlt := hf h
  rw [Metric.mem_ball, dist_zero_right] at hlt
  have hR : 0 < R := by exact_mod_cast (norm_nonneg _).trans_lt hlt
  exact (mem_cube hR x).mpr hlt

private theorem torus_sum (hf : tsupport f ⊆ Metric.ball 0 (R : ℝ))
    (n s : ℕ) (φ : Torus n s → ℝ) :
    torusField n s φ f = ∑ i : ↥(cube n R),
      φ (Critical.wrap n s i.val) • (mesh n ^ 3 * f (point n i.val)) := by
  rw [torusField, tsum_eq_sum (s := cube n R) (fun x hx => by rw [sample_zero hf n x hx, zero_mul])]
  rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Critical.wrap
  rw [smul_eq_mul]
  ring

private theorem lattice_square (hf : tsupport f ⊆ Metric.ball 0 (R : ℝ)) :
    Tendsto (fun n => mesh n ^ 3 * ∑ i : ↥(cube n R), f (point n i.val) ^ 2)
      atTop (𝓝 (∫ x, f x ^ 2)) := by
  simp only [sq]
  refine (lattice_integral_mul f f.continuous).congr' (Eventually.of_forall fun n => ?_)
  rw [tsum_eq_sum (s := cube n R) (fun x hx => by rw [sample_zero hf n x hx, zero_mul]),
    ← Finset.sum_coe_sort]

/-- For signed weights the symmetric row estimate uses
2 uᵢ uⱼ ≤ uᵢ² + uⱼ² before summation against the pair function. -/
private theorem weighted_row {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → I → ℝ} {a C : ℝ} (ha : 0 ≤ a)
    (hi : ∀ i j, Integrable (fun ω => X ω i * X ω j) μ)
    (hn : ∀ i j, 0 ≤ ∫ ω, X ω i * X ω j ∂μ)
    (hr : ∀ i, a * (∑ j, ∫ ω, X ω i * X ω j ∂μ) ≤ C) (u : I → ℝ) :
    Integrable (fun ω => (∑ i, X ω i • (a * u i)) ^ 2) μ ∧
    (∫ ω, (∑ i, X ω i • (a * u i)) ^ 2 ∂μ) ≤ C * (a * ∑ i, u i ^ 2) := by
  have hs (i j : I) : (∫ ω, X ω i * X ω j ∂μ) = ∫ ω, X ω j * X ω i ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hb := Infrared.row_bound (G := fun i j => ∫ ω, X ω i * X ω j ∂μ) hs hn ha hr u
  have he := HilbertSpin.second_moment_eq hi (fun i => a * u i)
  simp only [Real.norm_eq_abs, sq_abs] at he
  refine ⟨he.1, he.2.trans_le ((le_of_eq ?_).trans hb)⟩
  simp only [Infrared.form, Infrared.corr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply]
  ring

/-- The lifted row bound counts every copy of a torus site in the
observation cube. It therefore applies also to tests crossing a period. -/
private theorem finite_bound (p : Parameters) (s n : ℕ)
    (hf : tsupport f ⊆ Metric.ball 0 (R : ℝ)) {C : ℝ}
    (hc : (2 * (R : ℝ) + 1)^3 * Threshold.chi p p.mass n s ≤ C) :
    Integrable (fun X => X f ^ 2) (torusState (FieldTilt.zero p) n s).toMeasure ∧
    (∫ X, X f ^ 2 ∂(torusState (FieldTilt.zero p) n s).toMeasure) ≤
      C * (mesh n ^ 3 * ∑ i : ↥(cube n R), f (point n i.val) ^ 2) := by
  let w (i : ↥(cube n R)) := Critical.wrap n s i.val
  have hm : Measurable (fun X : Field => X f ^ 2) := (measurable_pi_apply f).pow_const 2
  rw [torusState, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable (measurable_torusField _ _).aemeasurable,
    integral_map (measurable_torusField _ _).aemeasurable hm.aestronglyMeasurable]
  have he := weighted_row (X := fun (φ : Torus n s → ℝ) i => φ (w i))
    (μ := (torus p s n p.mass).toMeasure) (pow_pos (mesh_pos n) 3).le
    (fun i j => torus_pair_integrable p p.mass (w i) (w j))
    (fun i j => torus_pair_nonneg p p.mass (w i) (w j))
    (fun i => (wrapped_row_le p p.mass R (w i)).trans hc) (fun i => f (point n i.val))
  simp only [Function.comp_def, torus_sum hf]
  exact he

/-- Apply lower semicontinuity with every constant strictly larger
than the limiting lattice bound. -/
private theorem pass_square {P : ℕ → State} (hq : LocalWeak P Q) {b : ℕ → ℝ} {B : ℝ}
    (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Integrable (fun X => X f ^ 2) (P n).toMeasure ∧
      (∫ X, X f ^ 2 ∂(P n).toMeasure) ≤ b n) :
    Integrable (fun X => X f ^ 2) Q.toMeasure ∧ (∫ X, X f ^ 2 ∂Q.toMeasure) ≤ B := by
  have hd : Weak.Local (fun X => X f ^ 2) := by
    simpa only [sq] using SmearLimit.local_product f f
  have upper (A : ℝ) (hA : B < A) :
      Integrable (fun X => X f ^ 2) Q.toMeasure ∧ (∫ X, X f ^ 2 ∂Q.toMeasure) ≤ A := by
    refine Weak.moment_limit hq hd (fun _ => sq_nonneg _) ?_
    filter_upwards [h, hb.eventually (gt_mem_nhds hA)] with n hn hlt
    exact ⟨hn.1, hn.2.trans hlt.le⟩
  refine ⟨(upper (B + 1) (by linarith)).1, ?_⟩
  by_contra! hgt
  obtain ⟨A, hA, ha⟩ := exists_between hgt
  exact (not_lt_of_ge (upper A hA).2) ha

/-- A common second moment bound for all signed tests supported in
a fixed ball, with no derivative or supremum norm in the estimate. -/
theorem ball (bd : ReferencePair.Bound p) (hQ : Reference (FieldTilt.zero p) s Q)
    (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test, tsupport f ⊆ Metric.ball 0 R →
      Integrable (fun X => X f ^ 2) Q.toMeasure ∧
      (∫ X, X f ^ 2 ∂Q.toMeasure) ≤ C * ∫ x, f x ^ 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt R
  obtain ⟨B, hB⟩ := bd.finite p.mass s
  let C := (2 * (r : ℝ) + 1)^3 * (|B| + 1)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro f hf
  have hs := hf.trans (Metric.ball_subset_ball hr.le)
  refine pass_square hQ.2 ((lattice_square hs).const_mul C) ?_
  filter_upwards [hB] with n hn
  refine finite_bound p s n hs ?_
  exact mul_le_mul_of_nonneg_left
    ((hn.trans (le_abs_self B)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

/-- The chart version for remainders in the gluing construction. -/
theorem chart_bound (bd : ReferencePair.Bound p) (hQ : Reference (FieldTilt.zero p) s Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test, tsupport f ⊆ chart s →
      Integrable (fun X => X f ^ 2) Q.toMeasure ∧
      (∫ X, X f ^ 2 ∂Q.toMeasure) ≤ C * ∫ x, f x ^ 2 :=
  ball bd hQ ((side s : ℝ) / 2)

end CollarMoment
end QuarticField
end
