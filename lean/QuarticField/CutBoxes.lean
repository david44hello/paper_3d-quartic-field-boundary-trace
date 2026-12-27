-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Extremal
public import QuarticField.CutLemma

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped ENNReal

theorem admitted_eq (n : ℕ) (B : Finset Site) :
    Cut.admitted (mesh n) (Finset.univ : Finset (↥B)) = cutEvent n B := by
  ext φ
  simp [Cut.admitted, cutEvent, one_div]

theorem cutEvent_pos (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    0 < (pinned p n B η).toMeasure (cutEvent n B) := by
  have ht := Cut.positive_pins p n B η
  rw [admitted_eq] at ht
  exact pos_of_ne_zero (fun he => ht.ne' ((measureReal_eq_zero_iff (by finiteness)).mpr he))

theorem cutBox_exists (p : Parameters) (n R : ℕ) (plus : Bool) :
    ∃! P, CutBox p n R plus P := by
  let B := cube n R
  let η := fixedPins n R plus
  let μ := (pinned p n B η).toMeasure
  let E := cutEvent n B
  let ν := (μ E)⁻¹ • (μ.restrict E).map (boxField n B)
  have hp : 0 < μ E := cutEvent_pos _ _ _ _
  have hn : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply, Measure.map_apply (measurable_boxField n B)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)
  refine ⟨⟨ν, hn⟩, ⟨hp, rfl⟩, ?_⟩
  exact fun P h => Subtype.ext h.2

/-- Uniform event comparison between the cut and uncut extremal boxes.
The right side is useful at fixed radius, or when the cardinality grows
slowly enough compared with the decay in the mesh. -/
theorem cutBox_variation (p : Parameters) (hg : Cut.GreenBounds) (hc : Cut.FiniteComparisons) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (R : ℕ) (plus : Bool) (P : State),
      CutBox p n R plus P → ∀ A, MeasurableSet A →
      |(fixedBox p n R plus).toMeasure.real A - P.toMeasure.real A| ≤
        2 * (cube n R).card * Real.exp (-c / Real.sqrt (mesh n)) := by
  obtain ⟨c, hp, he⟩ := Cut.pinned_cost p hg hc
  refine ⟨c, hp, ?_⟩
  filter_upwards [he] with n hn
  intro R plus P hcut A hA
  let B := cube n R
  let η := fixedPins n R plus
  let μ := (pinned p n B η).toMeasure
  let E := cutEvent n B
  let D := boxField n B ⁻¹' A
  have eq : P.toMeasure.real A = μ.real (D ∩ E) / μ.real E := by
    have eq' : P.toMeasure = (μ E)⁻¹ • (μ.restrict E).map (boxField n B) := hcut.2
    rw [measureReal_def, eq', smul_apply, Measure.map_apply (measurable_boxField n B) hA,
      Measure.restrict_apply (measurable_boxField n B hA), smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
    rfl
  have h0 : (fixedBox p n R plus).toMeasure.real A = μ.real D := by
    change (μ.map (boxField n B)).real A = _
    rw [measureReal_def, Measure.map_apply (measurable_boxField n B) hA]
    rfl
  rw [eq, h0]
  have h := (hn B η (fixed_admissible n R plus)).2 Finset.univ
  rw [admitted_eq, Finset.card_univ, Fintype.card_coe] at h
  exact h.2.2 D (measurable_boxField n B hA)

theorem cube_card_bound (n R : ℕ) :
    ((cube n R).card : ℝ) ≤ (2 * R / mesh n)^3 := by
  have card : (cube n R).card ≤ (2 * (R * 2^(n+1)))^3 := by
    unfold cube
    simp only [Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rw [Int.toNat_le]
    push_cast
    linarith
  have hr : ((cube n R).card : ℝ) ≤ (2 * ((R:ℝ) * 2^(n+1)))^3 := by exact_mod_cast card
  refine hr.trans (le_of_eq ?_)
  unfold mesh
  rw [inv_pow, div_inv_eq_mul, mul_assoc]

theorem mem_cube {n R : ℕ} (hR : 0 < R) (x : Site) :
    x ∈ cube n R ↔ ‖point n x‖ < R := by
  let k : ℤ := (R : ℤ) * 2^(n+1)
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have he : (R:ℝ) / mesh n = (k : ℝ) := by
    unfold k mesh
    push_cast
    rw [inv_pow, div_inv_eq_mul]
  have hcoord (i : Fin 3) : ‖point n x i‖ < R ↔ 1-k ≤ x i ∧ x i ≤ k-1 := by
    rw [point, Real.norm_eq_abs, abs_mul, abs_of_pos (mesh_pos n),
      ← lt_div_iff₀' (mesh_pos n), he]
    have e : |(x i : ℝ)| < (k:ℝ) ↔ |x i| < k := by exact_mod_cast Iff.rfl
    rw [e, abs_lt]
    omega
  rw [pi_norm_lt_iff hr, cube, Finset.mem_Icc]
  change ((∀ i, 1-k ≤ x i) ∧ ∀ i, x i ≤ k-1) ↔ _
  simp_rw [hcoord]
  exact (forall_and).symm

theorem cube_region {n R : ℕ} (hR : 0 < R) : IsCube n (cube n R) := by
  exact ⟨0, R, by exact_mod_cast hR, fun x => by rw [sub_zero, mem_cube hR]⟩

/-- The probability of removing the cut in a fixed cube vanishes with
the mesh, despite the increasing number of free sites. -/
theorem cut_error_vanishes (R : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => 2 * (cube n R).card * Real.exp (-c / Real.sqrt (mesh n)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (mesh n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      Real.sqrt_pos.mpr (mesh_pos n)⟩
    simpa using Cut.mesh_small.sqrt
  have hu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℕ) c hc).comp
    ht.inv_tendsto_nhdsGT_zero
  have hv : Tendsto (fun n => 2 * (2 * R / mesh n)^3 *
      Real.exp (-c / Real.sqrt (mesh n))) atTop (𝓝 0) := by
    have h := hu.const_mul (2 * (2*(R:ℝ))^3)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Pi.inv_apply, Real.rpow_natCast, div_eq_mul_inv]
    rw [show (Real.sqrt (mesh n))⁻¹ ^ 6 = (mesh n)⁻¹ ^ 3 by
      rw [show (6:ℕ) = 2*3 by decide, pow_mul, inv_pow, Real.sq_sqrt (mesh_pos n).le]]
    ring
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hv
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cube_card_bound n R)
    (by norm_num)) (Real.exp_pos _).le

theorem fixed_cube_removal (p : Parameters) (hg : Cut.GreenBounds) (hc : Cut.FiniteComparisons)
    (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (plus : Bool) (P : State), CutBox p n R plus P →
      ∀ A, MeasurableSet A →
        |(fixedBox p n R plus).toMeasure.real A - P.toMeasure.real A| < ε := by
  obtain ⟨c, hpos, h⟩ := cutBox_variation p hg hc
  filter_upwards [h, (cut_error_vanishes R hpos).eventually (gt_mem_nhds hε)]
    with n hn he
  exact fun b P hp A hA => (hn R b P hp A hA).trans_lt he

end QuarticField
end
