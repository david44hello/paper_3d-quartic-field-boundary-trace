-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ZeroMode

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open Finset

variable {I : Type} [Fintype I]

theorem L_add (J : I → I → ℝ) (u v : I → ℝ) : L J (u+v) = L J u + L J v := by
  ext i
  simp only [L, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem corr_add (G : I → I → ℝ) (i : I) (u v : I → ℝ) :
    corr G i (u+v) = corr G i u + corr G i v := by
  simp [corr,mul_add,sum_add_distrib]

theorem form_symm {G : I → I → ℝ} (hs : ∀ x y, G x y = G y x) (u v : I → ℝ) :
    form G u v = form G v u := by
  simp only [form, corr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]; ring

theorem form_add (G : I → I → ℝ) (u v w : I → ℝ) :
    form G (u+v) w = form G u w + form G v w := by
  simp [form, add_mul, sum_add_distrib]

theorem form_sum (G : I → I → ℝ) (u v w : I → ℝ) :
    form G u (v+w) = form G u v + form G u w := by
  simp [form, corr_add, mul_add, sum_add_distrib]

theorem charged (G : I → I → ℝ) (x : I) (v : I → ℝ) :
    form G (charge x) v = corr G x v := by
  simp [form, charge, ite_mul]

theorem at_charge (G : I → I → ℝ) (x y : I) : corr G x (charge y) = G x y := by
  simp [corr, charge]

theorem energy_charge (v : I → ℝ) (x y : I) :
    (∑ i, v i * (charge x + charge y) i) = v x + v y := by
  simp [charge, mul_add, sum_add_distrib]

/-- Test Gaussian domination with a potential whose image under the
positive lattice Laplacian is a sum of two charges minus a nonnegative
remainder. No estimate at the zero mode occurs here. -/
theorem two_sites {G J : I → I → ℝ} (hf : Dominated J G)
    (hs : ∀ i j, G i j = G j i) (hn : ∀ i j, 0 ≤ G i j)
    (x y : I) (v q : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, 0 ≤ q i)
    (eq : L J v + q = charge x + charge y) :
    G x x + 2*G x y + G y y ≤
      v x + v y + 2 * (corr G x q + corr G y q) := by
  have he : (∑ i, v i * L J v i) ≤ v x + v y := by
    rw [← energy_charge, ← eq]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq i)) (hv i)
  have hq' : 0 ≤ form G q q := sum_nonneg fun i _ =>
    mul_nonneg (hq _) (sum_nonneg fun j _ => mul_nonneg (hn i j) (hq _))
  have h : form G (L J v + q) (L J v + q) ≤
      v x + v y + 2 * form G (L J v + q) q := by
    rw [form_add, form_sum, form_sum, form_add, form_symm hs q (L J v)]
    linarith only [hq', hf v, he]
  rw [eq] at h
  simp only [form_add, charged, corr_add, at_charge, hs y x] at h
  linarith only [h]

end Infrared

namespace Inputs
open Infrared

end Inputs

end QuarticField
end
