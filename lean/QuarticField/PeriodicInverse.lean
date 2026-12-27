-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SignedEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open Surface LatticeGibbs.Quartic
variable {n s : ℕ}

def inverse (n s : ℕ) : (Torus n s → ℝ) ≃ₗ[ℝ] (Torus n s → ℝ) :=
  (LinearEquiv.ofBijective (operator (interaction n adj) (mesh n^3))
    (bijective (Cut.bonds_symm n) (Cut.bonds_nonneg n) (pow_pos (mesh_pos n) _))).symm

theorem equation (u : Torus n s → ℝ) :
    operator (interaction n adj) (mesh n^3) (inverse n s u) = u :=
  (inverse n s).symm_apply_apply u

/-- The massive free covariance in counting coordinates. -/
def freePair (n s : ℕ) (i j : Torus n s) := inverse n s (charge j) i

theorem free_repr (u : Torus n s → ℝ) (i : Torus n s) :
    corr (freePair n s) i u = inverse n s u i := by
  have he : u = ∑ j : Torus n s, u j • charge j := by
    ext k
    simp [Finset.sum_apply,charge]
  conv_rhs => rw [he,map_sum,Finset.sum_apply]
  unfold corr freePair
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem integrable_products (p : Parameters) (i j : Torus n s) :
    Integrable (fun φ => φ i * φ j) (periodic {p with field := 0} n s).toMeasure :=
  integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i j

theorem second_eq (p : Parameters) (u : Torus n s → ℝ) :
    let μ := (periodic {p with field := 0} n s).toMeasure
    Integrable (fun φ => smear u φ ^ 2) μ ∧
    (∫ φ, (smear u φ)^2 ∂μ) = form (base p n s) u u := by
  simp_rw [show base p n s = fun i j =>
    ∫ φ, φ i * φ j ∂(periodic {p with field := 0} n s).toMeasure from
      funext fun i => funext fun j => base_eq p i j]
  exact second _ (integrable_products p) u

theorem twice (p : Parameters) (v w : Torus n s → ℝ) :
    form (base p n s) (v+w) (v+w) ≤ 2 * (form (base p n s) v v + form (base p n s) w w) := by
  obtain ⟨ha,ea⟩ := second_eq p (v+w)
  obtain ⟨hb,eb⟩ := second_eq p v
  obtain ⟨hc,ec⟩ := second_eq p w
  have ht := integral_mono ha ((hb.add hc).const_mul 2)
    (show ∀ x, smear (v+w) x ^ 2 ≤ 2*((fun x => smear v x ^ 2) + (fun x => smear w x ^ 2)) x from
      fun x => by
        have he : smear (v+w) x = smear v x + smear w x := by
          simp [smear,add_mul,Finset.sum_add_distrib]
        rw [he,Pi.add_apply]
        nlinarith only [sq_nonneg (smear v x - smear w x)])
  simp only [ea,integral_const_mul,Pi.add_apply,integral_add hb hc,eb,ec] at ht
  exact ht

theorem signed_bound {p : Parameters} (dom : Inputs.GaussianDomination p)
    (spin : Inputs.PairInequalities) {H : ℝ} (hH : 1 ≤ H)
    (hm : Threshold.chi p p.mass n s ≤ H) (u : Torus n s → ℝ) :
    form (base p n s) u u ≤ 2*H * form (freePair n s) u u := by
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let a := mesh n^3
  let v := inverse n s u
  let w : Torus n s → ℝ := fun i => a*v i
  have he : L J v + w = u := equation u
  have hg : form (freePair n s) u u =
      (∑ i, v i * L J v i) + a * ∑ i, v i^2 := by
    refine Eq.trans ?_ (exact_energy J a v)
    rw [show operator J a v = u from equation u]
    simp only [form,free_repr,smear,v]
  have hb := twice p (L J v) w
  rw [he] at hb
  have hd := (dom n s v).trans (le_mul_of_one_le_left
    (dirichlet (Cut.bonds_symm _) (Cut.bonds_nonneg _) v) hH)
  have hr : form (base p n s) w w ≤ H*(a * ∑ i, v i^2) :=
    row_bound (fun _ _ => pair_symm _ _ _ _ _) (S_nn p spin) (pow_pos (mesh_pos n) 3).le
      (fun i => (row_identity p i).trans_le hm) v
  rw [hg]
  exact hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hd hr) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold J; ring))

/-- The signed quadratic estimate, including the constant mode, via
the massive resolvent and Gaussian domination in physical space. -/
theorem trace_energy {p : Parameters} (dom : Inputs.GaussianDomination p)
    (spin : Inputs.PairInequalities) (bump : Inputs.ChartMoments p) (s : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ u : Torus n s → ℝ,
      SharpEnergy.meanSquare (periodic {p with field := 0} n s).toMeasure (smear u) ≤
        ENNReal.ofReal (B * ∑ i, ∑ j, u i * freePair n s i j * u j) := by
  obtain ⟨C,hc⟩ := Bump.zero_mode bump p.mass s
  let H := max 1 C
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨2*H,by linarith,?_⟩
  filter_upwards [hc] with n hn
  intro u
  obtain ⟨hi,he⟩ := second_eq p u
  have h := (he.trans_le (signed_bound dom spin hH (hn.trans (le_max_right _ _)) u))
  have hform : form (freePair n s) u u = ∑ i, ∑ j, u i * freePair n s i j * u j := by
    simp only [form,corr,Finset.mul_sum,mul_assoc]
  rw [hform] at h
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun φ => by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

end Infrared

end QuarticField
end
