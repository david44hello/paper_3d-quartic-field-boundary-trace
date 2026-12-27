-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairLemma
public import QuarticField.SharpEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open LatticeGibbs.Quartic Surface
variable {I : Type} [Fintype I]

def smear (u φ : I → ℝ) := ∑ i, u i * φ i

theorem second (μ : Measure (I → ℝ))
    (hi : ∀ i j, Integrable (fun φ => φ i * φ j) μ) (u : I → ℝ) :
    Integrable (fun φ => smear u φ ^ 2) μ ∧
    (∫ φ, smear u φ ^ 2 ∂μ) = form (fun i j => ∫ φ, φ i * φ j ∂μ) u u := by
  have hm (i j : I) (_ : j ∈ Finset.univ) :=
    (hi i j).const_mul (u i * u j)
  have hi' (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun φ => ∑ j, u i*u j * (φ i*φ j)) μ := integrable_finsetSum _ (hm i)
  have he : (fun φ => smear u φ ^ 2) = fun φ => ∑ i, ∑ j, u i*u j * (φ i*φ j) := by
    funext φ
    rw [smear,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  refine ⟨integrable_finsetSum _ hi',?_⟩
  rw [integral_finsetSum _ hi',form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hm i),corr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

theorem row_bound {G : I → I → ℝ} (hs : ∀ i j, G i j = G j i)
    (hn : ∀ i j, 0 ≤ G i j) {a H : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ i, a * ∑ j, G i j ≤ H) (v : I → ℝ) :
    form G (fun i => a*v i) (fun i => a*v i) ≤ H * (a * ∑ i, v i^2) := by
  let E (i j : I) := a * (a * G i j) * v i ^ 2
  have hb : ∑ i, ∑ j, E i j ≤ H * (a * ∑ i, v i^2) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [E,← Finset.sum_mul,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrow i) ha) (sq_nonneg _)).trans_eq (by ring)
  have two : 2 * form G (fun i => a*v i) (fun i => a*v i) ≤
      (∑ i, ∑ j, E i j) + ∑ j, ∑ i, E j i := by
    conv_rhs => rhs; rw [Finset.sum_comm]
    simp only [form,corr,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold E
    rw [hs j i]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg a) (hn i j)) (sq_nonneg (v i-v j))]
  linarith only [hb,two]

theorem dirichlet {J : I → I → ℝ} (hs : ∀ i j, J i j = J j i)
    (hn : ∀ i j, 0 ≤ J i j) (v : I → ℝ) :
    0 ≤ ∑ i, v i * L J v i := by
  let E (i j) := v i * (J i j * (v i - v j))
  have he : 0 ≤ (∑ i, ∑ j, E i j) + ∑ j, ∑ i, E j i := by
    conv_rhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold E
    rw [hs j i]
    linarith only [mul_nonneg (hn i j) (sq_nonneg (v i-v j))]
  simp only [L,Finset.mul_sum]
  unfold E at he
  linarith only [he]

def operator (J : I → I → ℝ) (a : ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v := L J v + (fun i => a*v i)
  map_add' v w := by ext; simp only [L_add,Pi.add_apply]; ring
  map_smul' t v := by
    ext i
    simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul, RingHom.id_apply, mul_add,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

theorem exact_energy (J : I → I → ℝ) (a : ℝ) (v : I → ℝ) :
    smear (operator J a v) v = (∑ i, v i * L J v i) + a * ∑ i, v i^2 := by
  rw [smear,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    change (L J v i + a*v i)*v i = _
    ring

theorem bijective {J : I → I → ℝ} (hs : ∀ i j, J i j = J j i)
    (hn : ∀ i j, 0 ≤ J i j) {a : ℝ} (ha : 0 < a) :
    Function.Bijective (operator J a) := by
  suffices hi : Function.Injective (operator J a) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  have he := exact_energy J a v
  rw [h,smear] at he
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero] at he
  have hu : ∑ i, v i^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [he,dirichlet hs hn v]) ha
  ext i
  have hq := (Finset.single_le_sum (f := fun i => v i^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hu
  simp only [Pi.zero_apply]; nlinarith

end Infrared

end QuarticField
end
