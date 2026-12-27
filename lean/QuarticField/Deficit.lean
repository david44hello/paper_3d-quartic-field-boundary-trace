-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BallSums
public import QuarticField.SurfaceMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Finset Real

variable {n s : ℕ}

def R (s : ℕ) := (side s : ℝ) + 1

theorem R_one (s : ℕ) : 1 ≤ R s := by unfold R; simp

theorem diameter (x y : Torus n s) (ha : mesh n ≤ 1) :
    distance x y + mesh n ≤ R s := by
  refine add_le_add (Real.sqrt_le_iff.mpr ⟨by positivity, (sq_bound _ _).trans ?_⟩) ha
  nlinarith [sq_nonneg (side s : ℝ)]

/-- Geometric bounds on a discretized surface. -/
structure Layer (m ρ : Torus n s → ℝ) (c D : ℝ) : Prop where
  pos : 0 < c
  nn : 0 ≤ D
  nonneg : ∀ i, 0 ≤ m i
  lower : ∀ i, m i ≠ 0 → c * mesh n ^ 2 ≤ m i
  mesh_le : ∀ i, mesh n ≤ ρ i
  upper : ∀ i, ρ i ≤ 1
  edge : ∀ u t, m u = 0 → m t ≠ 0 → adj u t → ρ u ≤ 4 * mesh n
  sep : ∀ x y, m y ≠ 0 → ρ x / 3 ≤ distance x y + mesh n
  growth : ∀ x t, mesh n ≤ t →
    ballMass m (fun y => distance x y + mesh n) t ≤ D * t^2

theorem Layer.positive {m ρ : Torus n s → ℝ} {c D : ℝ} (h : Layer m ρ c D)
    (i) : 0 < ρ i := (mesh_pos _).trans_le (h.mesh_le _)

theorem Layer.mass {m ρ : Torus n s → ℝ} {c D : ℝ} (h : Layer m ρ c D)
    (x : Torus n s) (t : ℝ) :
    ballMass m (fun y => distance x y + mesh n) t ≤ D * t^2 := by
  by_cases ht : mesh n ≤ t
  · exact h.growth x t ht
  have h0 (i : Torus n s) : ¬distance x i + mesh n ≤ t :=
    fun he => ht ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans he)
  simp only [ballMass, h0, Finset.filter_false, sum_empty]
  exact mul_nonneg h.nn (sq_nonneg _)

def lossCost (s : ℕ) (C D : ℝ) := C^2 * (D + 2*D*(log (R s) + log 3 + 1))

theorem loss_nonneg {D : ℝ} (s : ℕ) (C : ℝ) (hD : 0 ≤ D) : 0 ≤ lossCost s C D := by
  have hr := log_nonneg (R_one s)
  have ht := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  unfold lossCost
  positivity

theorem Layer.square {m ρ : Torus n s → ℝ} {c D C : ℝ} (h : Layer m ρ c D)
    (x : Torus n s) (f : Torus n s → ℝ) (hc : 0 ≤ C) (hf : ∀ y, 0 ≤ f y)
    (hb : ∀ y, f y * (distance x y + mesh n) ≤ C) :
    (∑ y, m y * f y * f y) ≤ lossCost s C D * (1+|log (ρ x)|) := by
  let a := ρ x / 3
  let r := fun y => max a (distance x y + mesh n)
  let g := fun y => if m y ≠ 0 then f y else 0
  have ha : 0 < a := div_pos (h.positive _) (by norm_num)
  have har : a ≤ R s := (show a ≤ 1 from by unfold a; linarith [h.upper x]).trans (R_one _)
  have hr (i) : r i ≤ R s :=
    max_le har (diameter _ _ ((h.mesh_le i).trans (h.upper i)))
  have hg (i) : 0 ≤ g i := by unfold g; split; exact hf i; exact le_rfl
  have hg' (i) : g i * r i ≤ C := by
    by_cases hi : m i = 0
    · simpa [g, hi] using hc
    · simp only [g, r, a, ite_eq_left hi, max_eq_right (h.sep x i hi)]
      exact hb _
  have hm (t : ℝ) (ht : a ≤ t) (_ : t ≤ R s) : ballMass m r t ≤ D * t^2 := by
    simpa only [ballMass, r, max_le_iff, ht, true_and] using h.mass x t
  have eq : (∑ y, m y * f y * f y) = ∑ y, m y * g y * g y := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : m y = 0 <;> simp [g, hy]
  rw [eq]
  refine (square_surface ha har h.nn h.nonneg (fun i => le_max_left a _) hr hg hg' hm).trans ?_
  have hlog : log a = log (ρ x) - log 3 := log_div (h.positive _).ne' (by norm_num)
  have hy := abs_nonneg (log (ρ x))
  have hn := log_nonneg (R_one s)
  have ht := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  have hd := h.nn
  rw [lossCost, mul_assoc (C^2), hlog]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (log (ρ x))) hd,
    mul_nonneg (show 0 ≤ D + 2*D*(log (R s) + log 3) by positivity) hy, hd]

theorem base_eq (p : Parameters) (x y : Torus n s) :
    base p n s x y = ∫ φ, φ x * φ y ∂(periodic {p with field := 0} n s).toMeasure := by
  have h0 : (fun _ : Torus n s => mesh n ^ 3 * (0:ℝ) + 0) = 0 := by ext; simp
  unfold periodic QuarticField.law
  simp only [h0]
  rfl

/-- The bounds used here from Lemma 3.1. -/
structure PairControl (p : Parameters) (n s : ℕ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∀ x y, base p n s x y * (distance x y + mesh n) ≤ C
  difference : ∀ x y, |base p n s x y - green n (lift x y)| ≤ C

theorem penalty_control (spin : Inputs.PairInequalities) (p : Parameters)
    {m : Torus n s → ℝ} {k : ℝ} (hn : ∀ i, 0 ≤ m i) (hk : 0 ≤ k) (i j : Torus n s) :
    0 ≤ base p n s i j - torusPair p m k i j ∧
    base p n s i j - torusPair p m k i j ≤
      k * ∑ u, m u * base p n s i u * base p n s u j :=
  surface_loss spin (fun _ => diagonal p n) (Cut.bonds_symm n) (Cut.bonds_nonneg n)
    (mul_pos p.positive (pow_pos (mesh_pos n) _)) hn hk i j

theorem PairControl.bound_k (spin : Inputs.PairInequalities) {p : Parameters}
    {m : Torus n s → ℝ} {k C : ℝ} (h : PairControl p n s C) (hn : ∀ i, 0 ≤ m i)
    (hk : 0 ≤ k) (i j : Torus n s) :
    torusPair p m k i j * (distance i j + mesh n) ≤ C :=
  (mul_le_mul_of_nonneg_right (sub_nonneg.mp (penalty_control spin p hn hk i j).1)
    (add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le)).trans (h.bound i j)

theorem Layer.diagonal_loss (spin : Inputs.PairInequalities) {p : Parameters}
    {m ρ : Torus n s → ℝ} {k C c D : ℝ} (h : Layer m ρ c D)
    (hb : PairControl p n s C) (hk : 0 ≤ k) (x : Torus n s) :
    green n 0 - torusPair p m k x x ≤ C + k * (lossCost s C D * (1+|log (ρ x)|)) := by
  have hxx : lift x x = 0 := by ext; simp [lift]
  have h1 := (abs_le.mp (hb.difference x x)).1
  rw [hxx] at h1
  have h2 := (penalty_control spin p h.nonneg hk x x).2
  have hg : ∀ y, 0 ≤ base p n s x y := fun y =>
    spin.positive _ _ _ _ (Cut.bonds_symm n) (Cut.bonds_nonneg n)
      (mul_pos p.positive (pow_pos (mesh_pos n) 3)) x y
  have hs : ∑ u, m u * base p n s x u * base p n s u x =
      ∑ u, m u * base p n s x u * base p n s x u := by
    refine sum_congr rfl fun u _ => ?_
    exact congrArg (m u * base p n s x u * ·) (pair_symm _ _ _ u x)
  rw [hs] at h2
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (h.square x _ hb.nn hg (hb.bound x)) hk]

def cubicCost (s : ℕ) (C : ℝ) := 3 * C * (26 * C^2 * (side s : ℝ))

theorem potential_lower (spin : Inputs.PairInequalities) {p : Parameters}
    {m : Torus n s → ℝ} {k C : ℝ} (hb : PairControl p n s C) (hn : ∀ i, 0 ≤ m i)
    (hk : 0 ≤ k) (x : Torus n s) {d : ℝ} (hd : green n 0 - torusPair p m k x x ≤ d) :
    mesh n ^ 3 * (1+p.mass - 12*p.coupling*d - 96*p.coupling^2*cubicCost s C) ≤
      torusPotential p m k x := by
  have hc := cube_sum x (torusPair p m k x) hb.nn (torus_nn spin p m k x)
    (hb.bound_k spin hn hk x) (fun y => (sub_nonneg.mp
      (penalty_control spin p hn hk x y).1).trans
        (sub_le_iff_le_add'.mp (abs_le.mp (hb.difference x y)).2))
  unfold torusPotential potential conductance
  rw [sum_add_distrib, degree, ← mul_sum]
  exact cancel (mesh_pos n) p.positive le_rfl hd hc

def fineCost (p : Parameters) (s : ℕ) (C D : ℝ) :=
  |1+p.mass| + 12*p.coupling * (C + lossCost s C D) + 96*p.coupling^2*cubicCost s C

theorem Layer.fine (spin : Inputs.PairInequalities) {p : Parameters}
    {m ρ : Torus n s → ℝ} {k C c D : ℝ} (h : Layer m ρ c D)
    (hb : PairControl p n s C) (hk : 1 ≤ k) (x : Torus n s) :
    -(fineCost p s C D * k*(1+|log (ρ x)|) * mesh n^3) ≤ torusPotential p m k x := by
  have hk0 := zero_le_one.trans hk
  have ha := mesh_pos n
  have hl := p.positive
  have hc := hb.nn
  have hd := h.diagonal_loss spin hb hk0 x
  refine le_trans ?_ (potential_lower spin hb h.nonneg hk0 x hd)
  have hx : 1 ≤ k*(1+|log (ρ x)|) :=
    one_le_mul_of_one_le_of_one_le hk (le_add_of_nonneg_right (abs_nonneg _))
  have hz := mul_le_mul_of_nonneg_left hx (show 0 ≤ |1+p.mass| +
      12*p.coupling*C + 96*p.coupling^2*cubicCost s C by unfold cubicCost; positivity)
  rw [← neg_mul, mul_comm _ (mesh n ^ 3)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ha _).le
  unfold fineCost
  linarith only [hz, neg_le_abs (1 + p.mass)]

end Surface

end QuarticField
end
