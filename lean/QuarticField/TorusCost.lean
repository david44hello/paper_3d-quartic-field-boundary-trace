-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LayerAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open BlockChart Comparison
variable {n s R : ℕ} {p : Parameters} {D : ℝ}

def cutPeriodic (p : Parameters) (n s : ℕ) :=
  cutVolume p n (interaction n adj) (Laplace.constant n s p.field)

theorem cutPeriodic_eq (p : Parameters) (n s : ℕ) :
    cutPeriodic p n s = Split.normalized (periodic p n s).toMeasure
      (rangeSet (Torus n s) (mesh n)) := by
  rw [show (periodic p n s).toMeasure = Laplace.fieldLaw p n s (Laplace.constant n s p.field)
    from Laplace.periodic_eq p n s p.field]
  rfl

theorem periodic_half (p : Parameters) (spin : Inputs.SpinInequalities) (s : ℕ) :
    ∀ᶠ n in atTop, 1/2 ≤ (periodic p n s).toMeasure.real (rangeSet (Torus n s) (mesh n)) := by
  obtain ⟨c,hc,hcost⟩ := Cut.periodic_cost p Free.green_bounds spin.finite
  have ht : Tendsto (fun n => 2 * (Fintype.card (Torus n s):ℝ) * Real.exp (-c / √(mesh n)))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun n => √(mesh n)) atTop (𝓝[>] 0) := by
      exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using Cut.mesh_small.sqrt,
        Eventually.of_forall fun n => Real.sqrt_pos.mpr (mesh_pos n)⟩
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℕ) c hc).comp
      hu.inv_tendsto_nhdsGT_zero).const_mul (2*(side s:ℝ)^3)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Pi.inv_apply, Real.rpow_natCast, div_eq_mul_inv]
    rw [show (√(mesh n))⁻¹ ^ 6 = (mesh n)⁻¹ ^ 3 by
      rw [show (6:ℕ) = 2*3 by decide, pow_mul, inv_pow, Real.sq_sqrt (mesh_pos n).le],
      ← PeriodicMass.volume_eq s n]
    have ha := mesh_pos n
    field_simp
  filter_upwards [hcost,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn he
  have hb := ((hn s).2 Finset.univ).2.1
  rw [Finset.card_univ] at hb
  have hs := probReal_add_probReal_compl (μ := (periodic p n s).toMeasure)
    (range_meas (Torus n s) (mesh n))
  unfold rangeSet at *
  linarith only [hs,hb,he]

theorem remove_cut (hc : 1/2 ≤ (periodic p n s).toMeasure.real
    (rangeSet (Torus n s) (mesh n))) {F : (Torus n s → ℝ) → ℝ}
    (hf : Measurable F) (hb : ∀ φ, F φ ∈ Icc 0 1) :
    (∫ φ, F φ ∂cutPeriodic p n s) ≤ 2 * ∫ φ, F φ ∂(periodic p n s).toMeasure := by
  let μ := (periodic p n s).toMeasure
  have hi : Integrable F μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hn : 0 ≤ᵐ[μ] F := ae_of_all _ fun x => (hb x).1
  rw [cutPeriodic_eq, Split.normalized_integral,div_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le hc)]
  refine (setIntegral_le_integral hi hn).trans ?_
  have h := mul_le_mul_of_nonneg_left hc (integral_nonneg_of_ae hn)
  unfold μ at h
  linarith only [h]

theorem cut_compare (h : SeparatedTests p n D) (hr : 0 < R)
    {F : (↥(cube n R) → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Icc 0 1)
    {η : Pins (cube n (2*R))} (hη : admissible n η) :
    (∫ φ, F (inBox φ) ∂(cutPinned p n (cube n (2*R)) η).toMeasure) ≤
      Real.exp (D*(centers R).card) *
        (∫ φ, F (onTorus (R := R) φ) ∂cutPeriodic p n (4*R-1)) := by
  let d := TorusChart.chart (fits_big n hr) p
  let G := F ∘ (inBox (n := n) (R := R))
  have hu (φ) : |G φ| ≤ 1 := (abs_of_nonneg (hb _).1).trans_le (hb _).2
  obtain ⟨hrw,hi,ha⟩ := d.replace (Cut.bonds_symm _) (hf.comp inBox_meas) hu
  have hp : IsProbabilityMeasure (cutPeriodic p n (4*R-1)) := prob _ _ _ _
  let v := ∫ φ, F (inBox φ) ∂(cutPinned p n (cube n (2*R)) η).toMeasure
  have he : (∫ φ, F (onTorus (R := R) φ) ∂cutPeriodic p n (4*R-1)) =
      ∫ φ, (∫ x, G x ∂(cutPinned p n (cube n (2*R))
        (d.pin (Split.right d.A φ))).toMeasure) ∂cutPeriodic p n (4*R-1) := hrw
  rw [he,← integral_const_mul]
  refine le_trans (le_of_eq (show v = ∫ _φ, v ∂cutPeriodic p n (4*R-1) by simp))
    (integral_mono_ae (integrable_const _) (hi.const_mul _) ?_)
  filter_upwards [ha] with φ hφ
  exact layer_comparison h hr hf hb hη hφ

end BoundaryCost

end QuarticField
end
