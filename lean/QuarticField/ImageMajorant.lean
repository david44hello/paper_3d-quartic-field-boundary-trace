-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine
public import QuarticField.Shells

@[expose] public section
noncomputable section
open scoped Classical
namespace QuarticField.Heat
open QuarticField.Geometry

theorem point_images (n s : ℕ) (z k : Site) :
    point n (images n s z k) = translate s (point n z) k := by
  funext i
  simp only [point, images, translate, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mesh_period]

/-- Leave an extra half unit around the closed fundamental cube so
the estimates also apply to sequences approaching its boundary. -/
theorem radius_le_translate (s : ℕ) {z : Space} (hz : ‖z‖ ≤ (side s : ℝ) / 2 + 1/2)
    {k : Site} (hk : k ≠ 0) :
    1 ≤ (radius k : ℝ) ∧ (radius k : ℝ)/2 ≤ ‖translate s z k‖ := by
  have hr : 1 ≤ radius k := by
    by_contra! h
    apply hk
    funext i
    have hi : (k i).natAbs ≤ radius k :=
      Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)
    change k i = 0
    omega
  have hr' : 1 ≤ (radius k : ℝ) := by exact_mod_cast hr
  refine ⟨hr', ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (k j).natAbs)
  have he : (radius k : ℝ) = |(k i : ℝ)| := by
    rw [radius, hi]
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs (k i))
  have hs : 2 ≤ (side s : ℝ) := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
  have h : (side s : ℝ) * (radius k : ℝ) ≤ ‖translate s z k‖ + ‖z‖ := by
    rw [he, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (side s)), ← abs_mul,
      show (side s : ℝ) * (k i : ℝ) = translate s z k i - z i by simp [translate]]
    exact (abs_sub _ _).trans (add_le_add
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i))
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)))
  nlinarith only [h, hz, hs, hr', mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr')]

/-- The zero term is zero by the convention for real inversion. -/
def imageBound (k : Site) : ℝ := ((radius k : ℝ)^5)⁻¹

theorem imageBound_nonneg (k : Site) : 0 ≤ imageBound k := by
  unfold imageBound
  positivity

theorem imageBound_shell (S : Finset Site) (r : ℕ) :
    (∑ k : ↥S with radius k.val = r, imageBound k.val) ≤ 104 * ((r : ℝ)^3)⁻¹ := by
  let T := Finset.univ.filter fun k : ↥S => radius k.val = r
  have he : (∑ k ∈ T, imageBound k.val) = (T.card : ℝ) * ((r : ℝ)^5)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => by rw [imageBound, (Finset.mem_filter.mp hk).2]
  rw [he]
  by_cases h : r = 0
  · simp [h]
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hc : (T.card : ℝ) ≤ 26 * ((r : ℝ) + 1)^2 := by
    exact_mod_cast shell_card (fun k : ↥S => k.val) Subtype.val_injective r
  have hp : 0 < (r : ℝ) := zero_lt_one.trans_le hr
  calc
    _ ≤ (26 * (2 * (r : ℝ))^2) * ((r : ℝ)^5)⁻¹ := by
      refine mul_le_mul_of_nonneg_right (hc.trans ?_) (by positivity)
      gcongr
      linarith
    _ = _ := by field_simp; ring

theorem imageBound_summable : Summable imageBound := by
  have hp : Summable (fun r : ℕ => 104 * ((r : ℝ)^3)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).mul_left _
  refine summable_of_sum_le (c := ∑' r : ℕ, 104 * ((r : ℝ)^3)⁻¹) imageBound_nonneg ?_
  intro S
  have hm (k : ↥S) (_ : k ∈ Finset.univ) : radius k.val ∈ S.image radius :=
    Finset.mem_image_of_mem _ k.property
  rw [← Finset.sum_coe_sort S imageBound, ← Finset.sum_fiberwise_of_maps_to hm]
  exact (Finset.sum_le_sum fun r _ => imageBound_shell S r).trans
    (hp.sum_le_tsum _ fun _ _ => by positivity)

theorem image_majorant :
    ∃ g : Site → ℝ, Summable g ∧ (∀ k, 0 ≤ g k) ∧
      ∀ (s : ℕ) (z : Space), ‖z‖ ≤ (side s : ℝ) / 2 + 1/2 →
      ∀ k : Site, k ≠ 0 → 0 < ‖translate s z k‖ ∧ (‖translate s z k‖^5)⁻¹ ≤ g k := by
  refine ⟨fun k => 32 * imageBound k, imageBound_summable.mul_left _,
    fun k => mul_nonneg (by norm_num) (imageBound_nonneg k), ?_⟩
  intro s z hz k hk
  obtain ⟨hr, hl⟩ := radius_le_translate s hz hk
  have hp := half_pos (zero_lt_one.trans_le hr)
  refine ⟨hp.trans_le hl,(inv_anti₀ (pow_pos hp 5) (pow_le_pow_left₀ hp.le hl 5)).trans_eq ?_⟩
  change (((radius k : ℝ) / 2)^5)⁻¹ = 32 * ((radius k : ℝ)^5)⁻¹
  rw [div_pow,inv_div,div_eq_mul_inv]
  norm_num

end QuarticField.Heat
end
