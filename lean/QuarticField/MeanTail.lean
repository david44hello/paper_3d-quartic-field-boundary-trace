-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.UncutChart

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace HalfCube
open Laplace Cut TorusChart
variable {n s : ℕ} {p : Parameters}

theorem shell_bound (n s : ℕ) :
    (TorusChart.shell n s (Geometry.cube (size n))).card ≤ (cube n 1).card := by
  refine Finset.card_image_le.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨i,hi,he⟩ := exterior_neighbor hj
  have h := (Critical.radius_neighbor he).trans
    (Nat.add_le_add_right ((Geometry.mem_cube _ _).mp hi) 1)
  rw [plus_one] at h
  refine Shifted.cube_iff.mpr fun k => ?_
  have := Critical.radius_le.mp h k
  have h0 : 0 < (2:ℤ)^n := by positivity
  have h1 : ((2:ℕ)^n:ℤ) = (2:ℤ)^n := by norm_cast
  rw [Nat.cast_one,one_mul,pow_succ]
  omega

theorem rare {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, 2 * (cube n 1).card * Real.exp (-c / √(mesh n)) ≤ mesh n^2 := by
  have ht : Tendsto (fun n => √(mesh n)) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using mesh_small.sqrt,
      Eventually.of_forall fun n => Real.sqrt_pos.mpr (mesh_pos n)⟩
  have hu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10:ℕ) c hc).comp
    ht.inv_tendsto_nhdsGT_zero
  have hv : Tendsto (fun n => 2 * (2 / mesh n)^3 * Real.exp (-c / √(mesh n)) / mesh n^2)
      atTop (𝓝 0) := by
    have h := hu.const_mul 16
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Pi.inv_apply, Real.rpow_natCast, div_eq_mul_inv]
    rw [show (√(mesh n))⁻¹ ^ 10 = (mesh n)⁻¹ ^ 5 by
      rw [show (10:ℕ) = 2*5 by decide, pow_mul, inv_pow, Real.sq_sqrt (mesh_pos n).le]]
    ring
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have he := (div_le_iff₀ (pow_pos (mesh_pos n) 2)).mp hn.le
  rw [one_mul] at he
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by simpa only [Nat.cast_one,mul_one] using cube_card_bound n 1 :
      ((cube n 1).card:ℝ) ≤ (2 / mesh n)^3) (by norm_num : (0:ℝ) ≤ 2))
      (Real.exp_pos _).le).trans he

theorem bad (p : Parameters) (spin : Inputs.SpinInequalities) :
    ∀ᶠ n in atTop, ∀ s, (periodic p n s).toMeasure.real (event (fits n s))ᶜ ≤ mesh n^2 ∧
      (periodic p n s).toMeasure.real (event (fits n s))ᶜ ≤ 1/2 := by
  obtain ⟨c,hc,he⟩ := periodic_cost p Free.green_bounds spin.finite
  have hs : Tendsto (fun n => mesh n^2) atTop (𝓝 0) := by simpa using mesh_small.pow 2
  filter_upwards [he,rare hc,hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hr hsmall
  intro s
  rw [event_eq]
  have ht := (hn s).2 (TorusChart.shell n s (Geometry.cube (size n)))
  have hh := ht.2.1.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (shell_bound n s)) (by norm_num : (0:ℝ) ≤ 2))
      (Real.exp_pos _).le).trans hr)
  exact ⟨hh,hh.trans hsmall.le⟩

theorem variance (p : Parameters) (spin : Inputs.SpinInequalities) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ s, ∀ i : Torus n s,
      let μ := (periodic p n s).toMeasure
      mesh n^2 * ((∫ φ, φ i^2 ∂μ) - (spinMean μ i)^2) ≤ D := by
  obtain ⟨C,hC,hc⟩ := bare_lower p Free.green_bounds
  refine ⟨secondConstant p.coupling C,(constant_pos _ _).le,?_⟩
  filter_upwards [hc,mesh_small.eventually (gt_mem_nhds zero_lt_one)] with n hn ha
  intro s i
  have ha' := mesh_pos n
  have ht := (spin.finite _ _ _ _ (p.bare n) ha' p.positive (bonds_symm n) (bonds_nonneg n)).domination
    (constant n s p.field) i
  have hs := max_second ha' ha.le p.positive hC hn (bonds_symm n) (bonds_nonneg n)
    (fun i : Torus n s => bonds_le n i Finset.univ) i
  have hv : mesh n ≤ √(mesh n) := by
    rw [Real.le_sqrt ha'.le ha'.le]
    nlinarith only [mul_le_mul_of_nonneg_left ha.le ha'.le]
  dsimp only
  rw [show (periodic p n s).toMeasure = fieldLaw p n s (constant n s p.field)
      from Laplace.periodic_eq p n s p.field]
  refine (mul_le_mul_of_nonneg_left (ht.trans hs) (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (mesh n^2),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv ha'.le) (constant_pos _ _).le

end HalfCube

end QuarticField
end
