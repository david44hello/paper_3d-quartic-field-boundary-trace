-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Restore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open QuarticField.Geometry Inputs Cut LatticeGibbs.Quartic

variable {I V : Type} [Fintype I] [Fintype V]

omit [Fintype V] in
theorem mean_product (μ : Measure (V → ℝ)) (u : I → V)
    (hi : ∀ i j, Integrable (fun φ : V → ℝ => φ i * φ j) μ) :
    (∫ φ, mean (fun i => φ (u i)) ^ 2 ∂μ) =
      (∑ i, ∑ j, ∫ φ, φ (u i)*φ (u j) ∂μ) / (Fintype.card I:ℝ)^2 := by
  have h (i : I) (j : I) (_ : j ∈ Finset.univ) := hi (u i) (u j)
  have hh (i : I) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (h i)
  conv_lhs =>
    simp only [mean, div_pow]
    simp only [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ hh]
  simp_rw [integral_finsetSum _ (h _), sq]

variable {n s R : ℕ} {p : Parameters} {G : Site → ℝ} {U C : ℝ}
def sites (n s R : ℕ) (hR : 8 ≤ R) (hs : 8*R ≤ side s) :=
  sample n s R (lt_of_lt_of_le (by decide : 0 < 8) hR) hs

variable (hR : 8 ≤ R) (hs : 8*R ≤ side s)

theorem sample_card_pos (n R : ℕ) : 0 < (Fintype.card (Box (half n R)) : ℝ) := by
  rw [Fintype.card_coe, Geometry.cube_card]
  positivity

theorem pair_sum (hg : ∀ z, 0 ≤ G z) (hc : 0 ≤ C) (hA : spatialScale G n R ≤ C / R)
    (w : Box (half n R)) :
    (∑ v, G (recenter (sites n s R hR hs w) (sites n s R hR hs v))) ≤
      Fintype.card (Box (half n R)) * (C / R) := by
  let f := fun v => recenter (sites n s R hR hs w) (sites n s R hR hs v)
  have hu (v) : f v = v.val - w.val := by simp [f, recenter, sites, sample_coord]
  have hi : Function.Injective f := by
    intro u v huv
    rw [hu,hu] at huv
    exact Subtype.ext (sub_left_inj.mp huv)
  have hin : Finset.univ.image f ⊆ Geometry.cube (width n R) := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    rw [hu, Geometry.mem_cube, ← twice_half, two_mul]
    exact (radius_sub _ _).trans (Nat.add_le_add ((Geometry.mem_cube _ _).mp v.property)
      ((Geometry.mem_cube _ _).mp w.property))
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := G) hin (fun z _ _ => hg z)
  rw [Finset.sum_image hi.injOn] at hsub
  refine hsub.trans ?_
  have hr : 0 < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have ha := mesh_pos n
  apply le_of_mul_le_mul_left _ (pow_pos ha 3)
  rw [spatialScale, div_le_iff₀ (pow_pos hr _)] at hA
  refine hA.trans ?_
  rw [mul_comm (C / R), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sample_volume n R) (div_nonneg hc hr.le)

theorem pair_good (spin : SpinInequalities) (add : AddBonds) (meanAdd : EnlargeMean)
    (hg : ∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z)))
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U))
    {y} (hy : y ∈ good n s R) (w v : Box (half n R)) :
    let u := sites n s R hR hs
    (∫ φ, φ (u w)*φ (u v) ∂conditioned p n s R y) ≤
      G (recenter (u w) (u v)) + U^2 := by
  let u := sites n s R hR hs
  let μ := conditioned p n s R y
  have hx (j) : |spinMean μ (u j)| ≤ U := good_mean spin meanAdd hR hs hu hy j
  have hb : spinMean μ (u w) * spinMean μ (u v) ≤ U^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hx w) (hx v) (abs_nonneg _) ((abs_nonneg _).trans (hx w))
  have ht : (∫ φ, φ (u w) * φ (u v) ∂μ) - spinMean μ (u w) * spinMean μ (u v) ≤
      zeroPair p n s R (u w) (u v) :=
    (spin.covariance _ (bonds n s R) _ _ _ (mesh_pos n) p.positive (bonds_sym _ _ _)
      (bonds_nn _ _ _) (field n s R y) (u w) (u v)).2
  exact sub_le_iff_le_add.mp (ht.trans (pair_le add hs hg _ _)) |>.trans (add_le_add le_rfl hb)

theorem conditioned_bound (spin : SpinInequalities) (add : AddBonds) (meanAdd : EnlargeMean)
    (hc : 0 ≤ C) (hG : ∀ z, 0 ≤ G z)
    (hg : ∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z)))
    (hA : spatialScale G n R ≤ C / R)
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U))
    {y} (hy : y ∈ good n s R) :
    (∫ φ, mean (fun w => φ (sites n s R hR hs w))^2 ∂conditioned p n s R y) ≤ C/R + U^2 := by
  let u := sites n s R hR hs
  let μ := conditioned p n s R y
  let N : ℝ := Fintype.card (Box (half n R))
  have hi (i j) : Integrable (fun φ => φ i * φ j) μ :=
    integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i j
  rw [mean_product μ u hi, div_le_iff₀ (pow_pos (sample_card_pos n R) _)]
  have h (w) : (∑ v, ∫ φ, φ (u w)*φ (u v) ∂μ) ≤ N*(C/R + U^2) := by
    refine (Finset.sum_le_sum fun v _ => pair_good hR hs spin add meanAdd hg hu hy w v).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add N]
    exact add_le_add (pair_sum hR hs hG hc hA w) le_rfl
  refine (Finset.sum_le_sum fun w _ => h w).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold N
  ring

end Critical

end QuarticField
end
