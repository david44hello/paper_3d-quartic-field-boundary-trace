-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Lattice

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Geometry
open Finset
variable {n s : ℕ}

theorem long (n s : ℕ) : 4 ≤ period n s := by
  exact Nat.mul_le_mul (show 2 ≤ side s by unfold side; omega)
    (Nat.le_self_pow (by omega : n+1 ≠ 0) 2)

theorem mesh_period (n s : ℕ) : mesh n * (period n s : ℝ) = side s := by
  rw [period, mesh]
  push_cast
  rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem one_lift (n s : ℕ) : (1 : ZMod (period n s)).valMinAbs = 1 := by
  have := long n s
  rw [ZMod.valMinAbs_spec]
  exact ⟨by simp, by simp only [Set.mem_Ioc]; omega⟩

theorem neg_lift (n s : ℕ) : (-1 : ZMod (period n s)).valMinAbs = -1 := by
  have := long n s
  rw [ZMod.valMinAbs_spec]
  exact ⟨by simp, by simp only [Set.mem_Ioc]; omega⟩

theorem distinct (n s : ℕ) : (1 : ZMod (period n s)) ≠ -1 := by
  intro h
  have he := congrArg ZMod.valMinAbs h
  rw [one_lift, neg_lift] at he
  norm_num at he

theorem unit_ne (n s : ℕ) : (1 : ZMod (period n s)) ≠ 0 := by
  intro h
  have he := congrArg ZMod.valMinAbs h
  rw [one_lift, ZMod.valMinAbs_zero] at he
  norm_num at he

theorem no_loop (x : Torus n s) : interaction n adj x x = 0 := by
  unfold interaction
  refine ite_eq_right ?_
  rintro ⟨i, h, -⟩
  apply unit_ne n s
  rcases h with h|h
  · exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · exact sub_eq_self.mp h.symm

def step (x : Torus n s) (a : Fin 3 × Bool) : Torus n s :=
  x + Pi.single a.1 (if a.2 then 1 else -1)

theorem step_inj (x : Torus n s) : Function.Injective (step x) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h' := congrFun (add_left_cancel (show x + _ = x + _ from h)) i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp_all [distinct n s, Ne.symm (distinct n s)]
  · cases b <;> simp [hij, unit_ne n s] at h'

theorem step_adj (x : Torus n s) (a : Fin 3 × Bool) : adj x (step x a) := by
  refine ⟨a.1, ?_, fun j hj => by simp [step, hj]⟩
  rcases a with ⟨i,b⟩
  cases b <;> simp [step, sub_eq_add_neg]

theorem step_surj (x y : Torus n s) (h : adj x y) : ∃ a, step x a = y := by
  obtain ⟨i, hi, h⟩ := h
  rcases hi with hi|hi
  · refine ⟨(i,true), ?_⟩
    ext j
    by_cases he : j = i
    · subst j; simp [step, hi]
    simp [step, he, h _ he]
  · refine ⟨(i,false), ?_⟩
    ext j
    by_cases he : j = i
    · subst j; simp [step, hi, sub_eq_add_neg]
    simp [step, he, h _ he]

theorem bond_sum (x : Torus n s) (f : Torus n s → ℝ) :
    ∑ y, interaction n adj x y * f y =
      mesh n * ∑ i : Fin 3, (f (step x (i,true)) + f (step x (i,false))) := by
  have eq : ∑ a, f (step x a) = ∑ y ∈ Finset.univ.filter (adj x), f y := by
    refine sum_bij (fun a _ => step x a) (fun a _ => mem_filter.mpr
      ⟨Finset.mem_univ _, step_adj x a⟩) (fun _ _ _ _ e => step_inj x e) ?_ (fun _ _ => rfl)
    intro y hy
    obtain ⟨a,ha⟩ := step_surj x y (mem_filter.mp hy).2
    exact ⟨a, Finset.mem_univ _, ha⟩
  rw [Fintype.sum_prod_type] at eq
  simp only [Fintype.sum_bool] at eq
  rw [eq, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : adj x y <;> simp [interaction, hy]

theorem degree (x : Torus n s) : (∑ y, interaction n adj x y) = 6*mesh n := by
  have he := bond_sum x (fun _ => 1)
  simp at he
  rw [he]
  ring

/-- Euclidean distance using shortest periodic displacements in each coordinate. -/
def axis (z : ZMod (period n s)) := mesh n * (z.valMinAbs.natAbs : ℝ)

def sqDist (x y : Torus n s) := ∑ i, axis (x i - y i) ^ 2

def distance (x y : Torus n s) := Real.sqrt (sqDist x y)

theorem sq_distance (x y : Torus n s) : distance x y ^ 2 = sqDist x y :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem sq_self (x : Torus n s) : sqDist x x = 0 := by simp [sqDist, axis]

theorem axis_nonneg (z : ZMod (period n s)) : 0 ≤ axis z :=
  mul_nonneg (mesh_pos n).le (by positivity)

theorem axis_max (z : ZMod (period n s)) : axis z ≤ (side s : ℝ) / 2 := by
  rw [axis, ← mesh_period n s, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mesh_pos _).le
  rw [le_div_iff₀ two_pos]
  exact_mod_cast (show z.valMinAbs.natAbs * 2 ≤ period n s by
    have := ZMod.natAbs_valMinAbs_le z; omega)

theorem axis_add (x y : ZMod (period n s)) : axis (x+y) ≤ axis x + axis y := by
  unfold axis
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mesh_pos _).le
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem sq_bound (x y : Torus n s) : sqDist x y ≤ 3 * ((side s : ℝ) / 2) ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin 3, ((side s : ℝ) / 2) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (axis_nonneg _) (axis_max _) _
    _ = _ := by simp

theorem axis_neg (x : ZMod (period n s)) : axis (-x) = axis x := by
  simp only [axis, ZMod.natAbs_valMinAbs_neg]

theorem axis_sub (x y z : ZMod (period n s)) :
    |axis (x-z) - axis (y-z)| ≤ axis (x-y) := by
  have h1 := axis_add (x-y) (y-z)
  have h2 := axis_add (y-x) (x-z)
  rw [sub_add_sub_cancel] at h1 h2
  rw [← neg_sub x y, axis_neg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem square_lipschitz (x y z : Torus n s) :
    |sqDist x z - sqDist y z| ≤ 3 * (side s : ℝ) * distance x y := by
  unfold sqDist
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (side s : ℝ) * distance x y := by
      refine sum_le_sum fun i _ => ?_
      rw [sq_sub_sq, abs_mul, abs_of_nonneg
        (add_nonneg (axis_nonneg _) (axis_nonneg _))]
      have hax : axis (x i - y i) ≤ distance x y := by
        apply Real.le_sqrt_of_sq_le
        exact single_le_sum (f := fun j => axis (x j - y j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact mul_le_mul (by linarith only [axis_max (x i - z i), axis_max (y i - z i)])
        ((axis_sub _ _ _).trans hax) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem cast_abs_sq (z : ℤ) : (z.natAbs : ℝ)^2 = (z : ℝ)^2 := by
  have hz : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs _
  have he : (z.natAbs : ℝ) = |(z : ℝ)| := by
    have hh := congrArg (fun v : ℤ => (v : ℝ)) hz
    simpa only [Int.cast_abs, Int.cast_natCast] using hh
  rw [he, sq_abs]

theorem lift_sq (x y : ZMod (period n s)) :
    axis (x+y)^2 ≤ mesh n ^ 2 * ((x.valMinAbs : ℝ) + y.valMinAbs)^2 := by
  rw [axis, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he := ZMod.natAbs_valMinAbs_add_le x y
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ ((x+y).valMinAbs.natAbs : ℝ))
    (show ((x+y).valMinAbs.natAbs : ℝ) ≤ ((x.valMinAbs + y.valMinAbs).natAbs : ℝ)
      by exact_mod_cast he) 2
  rwa [cast_abs_sq (x.valMinAbs + y.valMinAbs), Int.cast_add] at h

theorem axis_diff (x : ZMod (period n s)) :
    -(2 * mesh n ^ 2) ≤
      (axis x ^ 2 - axis (x+1) ^ 2) + (axis x ^ 2 - axis (x+(-1)) ^ 2) := by
  have h := lift_sq x 1
  have h' := lift_sq x (-1)
  rw [one_lift, Int.cast_one] at h
  rw [neg_lift, Int.cast_neg, Int.cast_one] at h'
  rw [show axis x ^ 2 = mesh n ^ 2 * (x.valMinAbs : ℝ)^2 by
    rw [axis, mul_pow, cast_abs_sq]]
  linarith only [h,h']

theorem step_diff (x z : Torus n s) (i : Fin 3) (b : Bool) :
    sqDist x z - sqDist (step x (i,b)) z =
      axis (x i - z i) ^ 2 - axis ((x i - z i) + (if b then 1 else -1)) ^ 2 := by
  unfold sqDist
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [step, add_sub_right_comm]
  · intro j _ hj
    simp [step, hj]

/-- The test is the actual squared distance. At the periodic seam it
is the minimum over possible lifts. Taking the lift based at x costs
at most 2a² per axis, which gives the needed one-sided bound. -/
theorem laplace_lower (x z : Torus n s) :
    -(6 * mesh n ^ 3) ≤
      ∑ y, interaction n adj x y * (sqDist x z - sqDist y z) := by
  rw [bond_sum]
  calc
    _ = mesh n * ∑ _ : Fin 3, -(2 * mesh n ^ 2) := by simp; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mesh_pos _).le
      rw [step_diff, step_diff]
      exact axis_diff (x i - z i)

end Geometry

end QuarticField
end
