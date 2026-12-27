-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inputs.Layer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Layer
open Buffered LatticeGibbs.Quartic

variable {p : Parameters} {n : ℕ} {r δ C : ℝ}

/-- If m more steps fit between the observation and the edge of the
r-neighbourhood of the fourth row, we can gain a factor 4⁻ᵐ. -/
theorem iterate (h : Estimates p n r δ C) (hr : 8*r ≤ 1/4)
    (hδ : 0 < δ) (hc : 0 < C) {x : Site} (hx : ‖point n x‖ = 4*r)
    (m : ℕ) (z : Site) (hz : dist (point n z) (point n x) + m*δ ≤ r) :
    mean p n r (25 / δ^2) 0 z ≤ (1/4 : ℝ)^m * C := by
  have near (y : Site) (hy : dist (point n y) (point n x) ≤ r) :
      3*r ≤ ‖point n y‖ ∧ ‖point n y‖ ≤ 7*r := by
    have hnorm := abs_le.mp ((abs_norm_sub_norm_le (point n y) (point n x)).trans
      (by rw [← dist_eq_norm]))
    constructor <;> linarith [dist_nonneg (x := point n y) (y := point n x)]
  induction m generalizing z with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hz
    rw [pow_zero,one_mul]
    exact h.interior z (near z hz).1 (near z hz).2
  | succ m ih =>
    push_cast at hz
    have fits (y : Site) (hy : dist (point n y) (point n z) ≤ δ) :
        dist (point n y) (point n x) + m*δ ≤ r := by
      linarith [dist_triangle (point n y) (point n z) (point n x)]
    rw [pow_succ' (1/4 : ℝ) m,mul_assoc]
    refine h.step z ?_ _ (by positivity) (fun y hy => ih y (fits y hy.le))
    intro y hy
    have hn := near y ((le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)*δ)).trans (fits y hy))
    exact Finset.mem_filter.mpr ⟨(mem_cube (by decide : 0 < 1) y).mpr (by
      norm_num; linarith [hn.2]),hn⟩

theorem small_sign (h : Estimates p n r δ C) (hr : 8*r ≤ 1/4) (hd : 0 < δ)
    (hc : 0 < C) (m : ℕ) (hm : (m:ℝ)*δ ≤ r)
    (hsmall : C * (11/10*((1/4 : ℝ)^m * C)) ≤ 1/2) :
    Real.tanh (gamma p n r (25/δ^2) / 4) ≤ 1/2 := by
  refine (h.exit _ (by positivity) (h.compare _ (by positivity) ?_)).trans hsmall
  intro z hz
  exact iterate h hr hd hc hz m z (by simpa)

theorem remove_tanh {x : ℝ} (h : Real.tanh (x / 4) ≤ 1/2) : x ≤ 4 := by
  have he : Real.tanh (x / 4) = (Real.exp (x/2) - 1) / (Real.exp (x/2) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      show x/2 = x/4+x/4 by ring,Real.exp_add]
    field_simp
  rw [he, div_le_iff₀ (by positivity)] at h
  linarith [Real.add_one_le_exp (x/2)]

theorem cost (h : Estimates p n r δ C) :
    energy p n r ≤ 8*C^2 := by
  have ha := mesh_pos n
  have hs : (layer n r).card ≤ (cube n 1).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hb : ((layer n r).card : ℝ) ≤ (2 / mesh n)^3 :=
    (Nat.cast_le.mpr hs).trans (by simpa using cube_card_bound n 1)
  have he : mesh n ^ 3 * ((layer n r).card : ℝ) ≤ 8 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [← mul_pow,mul_div_cancel₀ _ ha.ne']
    norm_num
  have sq (z) (hz : z ∈ layer n r) : (mean p n r 0 (1/mesh n) z)^2 ≤ C^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.both z hz) _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum sq) (pow_pos ha 3).le).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- Choose the number of contractions first, then a finer dyadic scale
and its mass. Both choices are independent of the mesh n. -/
theorem gamma_bound (boxes : ThinBoxes p) (ins : Insertion p) :
    ∀ᶠ k in atTop, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, gamma p n (mesh k) 0 ≤ B := by
  filter_upwards [boxes, Cut.mesh_small.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/32))] with k hk hr
  have hr' : 8*mesh k ≤ 1/4 := by linarith
  obtain ⟨C,hc,h⟩ := hk
  have hm0 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)
  have hm : Tendsto (fun m : ℕ => C * (11/10*((1/4 : ℝ)^m * C))) atTop (𝓝 0) := by
    simpa using ((hm0.mul_const C).const_mul (11/10)).const_mul C
  obtain ⟨m,hsmall⟩ := (hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have hl : Tendsto (fun l => (m:ℝ)*mesh l) atTop (𝓝 0) := by
    simpa using Cut.mesh_small.const_mul (m:ℝ)
  obtain ⟨l,hlk,hfit⟩ := ((eventually_ge_atTop k).and
    (hl.eventually (gt_mem_nhds (mesh_pos k)))).exists
  let τ := 25 / mesh l ^ 2
  have ht : 0 ≤ τ := by unfold τ; positivity
  refine ⟨4 + τ*(8*C^2),by positivity,?_⟩
  filter_upwards [h l hlk, eventually_ge_atTop l] with n hn hln
  exact (ins k n hr' (hlk.trans hln) τ ht).trans
    (add_le_add (remove_tanh (small_sign hn hr' (mesh_pos l) hc m hfit.le hsmall.le))
      (mul_le_mul_of_nonneg_left (cost hn) ht))

/-- The four uncut integrals on the free subgraph of the annulus. -/
def Four (p : Parameters) (k n : ℕ) (B : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Site) (J : I → I → ℝ),
    Function.Injective e → (∀ i, e i ∈ free n (mesh k)) →
    (∀ i j, J i j = interaction n adj (e i) (e j)) →
    ∀ u v w z : I → ℝ, u - w = z - v →
    Change n e (fun x => ‖point n x‖ ≤ mesh k) (u - w) →
    Change n e (fun x => ‖point n x‖ = 8*mesh k) (u - z) →
    let F := integralZ p n J
    F u * F v ≤ Real.exp B * (F w * F z)

theorem four_integrals (ext : Extremum p) (boxes : ThinBoxes p) (ins : Insertion p) :
    ∀ᶠ k in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, Four p k n B := by
  filter_upwards [gamma_bound boxes ins, Cut.mesh_small.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/32))] with k hk hr
  obtain ⟨B,hb,h⟩ := hk
  refine ⟨B,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop k] with n hn hkn
  intro I inst e J hi he hJ u v w z eq hu hv
  have b := (le_abs_self _).trans ((ext k n (by linarith) hkn I e J hi he hJ u v w z eq hu hv).trans hn)
  have pos (f : I → ℝ) : 0 < integralZ p n J f :=
    partitionFn_pos _ _ _ _ (qpos p n)
  exact (div_le_iff₀ (mul_pos (pos w) (pos z))).mp
    ((Real.log_le_iff_le_exp (div_pos (mul_pos (pos u) (pos v)) (mul_pos (pos w) (pos z)))).mp b)

end Layer

end QuarticField
end
