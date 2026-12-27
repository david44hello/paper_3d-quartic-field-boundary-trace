-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Shells
public import QuarticField.SurfaceRows
public import QuarticField.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Geometry
open Surface Finset
variable {n s : ℕ}

/-- Cubic comparison uses convexity at the *interacting* value. Thus only
the square of the interacting kernel needs to be integrated locally. -/
theorem cubic_compare {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x ≤ y + C) :
    x^3 ≤ y^3 + 3*C*x^2 := by
  linarith only [mul_nonneg (add_nonneg (mul_nonneg two_pos.le hx) hy) (sq_nonneg (x-y)),
    mul_le_mul_of_nonneg_right hc (sq_nonneg x)]

theorem cube_sum (x : Torus n s) (f : Torus n s → ℝ) {C D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ y, 0 ≤ f y) (hb : ∀ y, f y * (distance x y + mesh n) ≤ C)
    (he : ∀ y, f y ≤ green n (lift x y) + D) :
    mesh n ^ 3 * (∑ y, f y ^ 3) ≤ mesh n ^ 3 * (∑' z : Site, green n z ^ 3) +
      3 * D * (26 * C^2 * (side s : ℝ)) := by
  have ha := mesh_pos n
  have h := sum_le_sum (s := Finset.univ) fun y _ =>
    cubic_compare (hf y) (Free.nonnegative n _) (he y)
  rw [sum_add_distrib, ← mul_sum] at h
  have hq := (Free.cube_summable n).sum_le_tsum
    (Finset.univ.image (lift x)) (fun z _ => pow_nonneg (Free.nonnegative n z) _)
  rw [sum_image (lift_inj x).injOn] at hq
  refine (mul_le_mul_of_nonneg_left h (pow_pos ha _).le).trans ?_
  rw [mul_add, mul_left_comm (mesh n ^ 3) (3*D)]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left (square_sum x f hf hb) (by positivity))

def jumpCost (s : ℕ) (l C : ℝ) :=
  96*l^2 * (3*(side s : ℝ)*C) * (26*C^2 * (side s : ℝ))

/-- Control of the nonlocal jump when tested against distance squared. -/
theorem jump_lower (x z : Torus n s) (f : Torus n s → ℝ) (l : ℝ) {C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ y, 0 ≤ f y)
    (hb : ∀ y, f y * (distance x y + mesh n) ≤ C) :
    -(jumpCost s l C * mesh n ^ 3) ≤
      ∑ y, 96 * (l * mesh n ^ 3)^2 * f y ^ 3 * (sqDist x z - sqDist y z) := by
  have ha := mesh_pos n
  have h (y : Torus n s) :
      -(3*(side s : ℝ)*C) ≤ f y * (sqDist x z - sqDist y z) := by
    have he := (neg_le_abs _).trans (square_lipschitz x y z)
    have hh : f y * distance x y ≤ C :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.le) (hf y)).trans (hb y)
    linarith only [mul_le_mul_of_nonneg_left he (hf y),
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*(side s : ℝ))]
  calc
    _ ≤ -(96*l^2 * (3*(side s : ℝ)*C) * (mesh n ^ 3 * (∑ y, f y ^ 2)) * mesh n^3) := by
      unfold jumpCost
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (square_sum x f hf hb) (by positivity)) (by positivity))
    _ = ∑ y, 96 * (l * mesh n^3)^2 * f y ^ 2 * (-(3*(side s : ℝ)*C)) := by
      simp only [mul_sum, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (h y)
        (by positivity : 0 ≤ 96 * (l * mesh n^3)^2 * f y ^ 2)) (le_of_eq ?_)
      ring

theorem test_operator (x z : Torus n s) (P : Torus n s → Torus n s → ℝ) (l : ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ y, 0 ≤ P x y)
    (hb : ∀ y, P x y * (distance x y + mesh n) ≤ C) :
    -((6 + jumpCost s l C) * mesh n^3) ≤
      ∑ y, conductance (interaction n adj) (l*mesh n^3) P x y * (sqDist x z - sqDist y z) := by
  simp only [conductance, add_mul, sum_add_distrib, neg_add]
  exact add_le_add (laplace_lower x z) (jump_lower x z _ l hc hf hb)

end Geometry

end QuarticField
end
