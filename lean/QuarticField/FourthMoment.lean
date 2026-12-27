-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairConsequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic Surface

namespace Inputs

end Inputs

namespace ReferencePair
open Threshold PeriodicMass Finset

variable {I : Type} [Fintype I]

theorem contracts (G : I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (G i j*G k l + G i k*G j l + G i l*G j k)) =
      3 * (∑ i, ∑ j, G i j)^2 := by
  have he (i j : I) :
      (∑ k, ∑ l, G i l * G j k) = ∑ k, ∑ l, G i k * G j l := by rw [sum_comm]
  have hd (i : I) :
      (∑ j, ∑ k, ∑ l, G i k * G j l) = ∑ j, ∑ k, ∑ l, G i j * G k l := by rw [sum_comm]
  have hc : (∑ i, ∑ j, ∑ k, ∑ l, G i j * G k l) = (∑ i, ∑ j, G i j)^2 := by
    rw [sq]
    simp only [sum_mul]; simp only [mul_sum]
  simp only [sum_add_distrib]
  simp_rw [he,hd,hc]
  ring

theorem fourth_sum (input : Inputs.Lebowitz) {J : I → I → ℝ} (r : I → ℝ)
    {L : ℝ} (hs : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j) (hl : 0 < L) :
    let μ := gibbsMeasure J 0 r (fun _ => L)
    (∫ φ, (∑ i, φ i)^4 ∂μ) ≤ 3*(∫ φ, (∑ i, φ i)^2 ∂μ)^2 := by
  let μ := gibbsMeasure J 0 r (fun _ => L)
  let G := Surface.pair J r L
  let H := fun (i j k l : I) (φ : I → ℝ) => (φ i * φ j)*(φ k * φ l)
  have hi (i j k l : I) (_ : l ∈ Finset.univ) : Integrable (H i j k l) μ := by
    convert integrable_eval J 0 r (fun _ => L) (fun _ => hl)
      (MvPolynomial.X i * MvPolynomial.X j * (MvPolynomial.X k * MvPolynomial.X l)) using 1
    funext φ
    simp [H]
  have h3 (i j k : I) (_ : k ∈ Finset.univ) := integrable_finsetSum _ (hi i j k)
  have h2 (i j : I) (_ : j ∈ Finset.univ) := integrable_finsetSum _ (h3 i j)
  have h1 (i : I) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (h2 i)
  have ha (i j : I) (_ : j ∈ Finset.univ) := integrable_pair J 0 r (fun _ => L) (fun _ => hl) i j
  have hb (i : I) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (ha i)
  have ht (φ : I → ℝ) : (∑ i, φ i)^2 = ∑ i, ∑ j, φ i * φ j := by
    rw [sq]; simp only [sum_mul]; simp only [mul_sum]
  have h4 (φ : I → ℝ) : (∑ i, φ i)^4 = ∑ i, ∑ j, ∑ k, ∑ l, H i j k l φ := by
    rw [show 4 = (2:ℕ)+2 by decide, pow_add, ht]
    simp only [H,sum_mul]; simp only [mul_sum]
  have hq : (∫ φ, (∑ i, φ i)^2 ∂μ) = ∑ i, ∑ j, G i j := by
    simp_rw [ht]
    rw [integral_finsetSum _ hb]
    exact sum_congr rfl fun i _ => integral_finsetSum _ (ha i)
  change (∫ φ, (∑ i, φ i)^4 ∂μ) ≤ 3*(∫ φ, (∑ i, φ i)^2 ∂μ)^2
  rw [hq, ← contracts]
  simp_rw [h4]
  rw [integral_finsetSum _ h1]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (h2 i)]
  refine sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ (h3 i j)]
  refine sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ (hi i j k)]
  exact sum_le_sum fun l _ => input _ _ _ _ hs hn hl i j k l

theorem average_fourth (input : Inputs.Lebowitz) (p : Parameters) (m : ℝ) (n s : ℕ) :
    let μ := (torus p s n m).toMeasure
    (∫ φ, (PeriodicMass.average s n φ ^ 2)^2 ∂μ) ≤
      3*(∫ φ, PeriodicMass.average s n φ ^ 2 ∂μ)^2 := by
  let J := interaction n (@adj (ZMod (period n s)) _)
  let r := fun _ : Torus n s => diagonal {p with mass := m, field := 0} n
  have hl := mul_pos p.positive (pow_pos (mesh_pos n) 3)
  have h := fourth_sum input (J := J) r (Cut.bonds_symm n) (Cut.bonds_nonneg n) hl
  have hz : (fun _ : Torus n s => mesh n^3 * (0:ℝ) + 0) = 0 := by ext; simp
  dsimp only [torus, periodic, law]
  simp only [coe_gibbsLaw, hz, PeriodicMass.average, ← pow_mul,
    show (2:ℕ)*2 = 4 by decide, mul_pow, integral_const_mul]
  change (mesh n ^ 3 / (side s:ℝ)^3)^4 *
    (∫ φ, (∑ i, φ i)^4 ∂gibbsMeasure J 0 r (fun _ => p.coupling * mesh n^3)) ≤ _
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold J r
  ring

theorem moment_fourth {p : Parameters} (h : Bound p) (input : Inputs.Lebowitz)
    (m : ℝ) (s : ℕ) : PeriodicMass.fourth p s m := by
  obtain ⟨C,hc⟩ := h.finite m s
  refine ⟨3*(C / (side s : ℝ)^3)^2, ?_⟩
  filter_upwards [hc] with n hn
  let μ := (torus p s n m).toMeasure
  have hi (d : ℕ) : Integrable (fun φ => PeriodicMass.average s n φ ^ d) μ := by
    have hi' := Critical.local_integrable p m (n := n) (s := s) (fun i => i) d
    simp only [Critical.torus_mean] at hi'
    exact hi'
  refine ⟨(memLp_two_iff_integrable_sq (hi 2).aestronglyMeasurable).mpr ?_,
    (average_fourth input p m n s).trans ?_⟩
  · simp_rw [← pow_mul]
    exact hi 4
  have hs : 0 < (side s:ℝ) := by unfold side; positivity
  have hu : (∫ φ, PeriodicMass.average s n φ ^ 2 ∂μ) ≤ C / (side s:ℝ)^3 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    rw [chi_eq] at hn
    exact hn
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hu _) (by norm_num)

end ReferencePair

end QuarticField
end
