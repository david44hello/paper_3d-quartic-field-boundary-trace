-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FreeAway

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry Surface Inputs Finset
variable {n s m : ℕ} {K δ P : ℝ} {p : Parameters}

theorem lift_wrap (x y : Torus n s) {r : ℕ} (h : radius x y ≤ r) :
    ∃ w : Box r, Geometry.chart x w = y ∧ w.val = lift x y := by
  refine ⟨⟨lift x y, (Geometry.mem_cube _ _).mpr h⟩, ?_, rfl⟩
  ext i
  simp [Geometry.chart,lift]

theorem lower (spin : PairInequalities) (add : AddBonds)
    (hk : 0 < K) (hP : 0 ≤ P) (hδ : 0 < δ)
    (hm : δ ≤ mesh n * m) (hs : extent n m ≤ 1/2)
    (h : ∀ x : Torus n s, ∃ v, Column x m K v)
    (hc : ∀ w : Box m, mesh n * Geometry.radius w.val ≤ extent n m/2 →
      green n w.val - cubePair p n m (Geometry.center m) w ≤ P / extent n m)
    (x y : Torus n s) :
    green n (lift x y) ≤ base p n s x y + (3*K+P)/δ := by
  have ha := mesh_pos n
  have hp : 0 ≤ base p n s x y := spin.positive _ _ _ _
    (Cut.bonds_symm n) (Cut.bonds_nonneg n) (mul_pos p.positive (pow_pos ha _)) _ _
  have h1 := div_nonneg hP hδ.le
  have h2 := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hk.le) hδ.le
  rw [add_div]
  rcases le_or_gt (m/2) (radius x y) with hr|hr
  · linarith only [hp,h1, green_far hk hδ hm hs h (lift x y) hr]
  obtain ⟨w,hw,he⟩ := lift_wrap (r := m) x y (by omega)
  have hrad : 2 * Geometry.radius w.val ≤ m := by rw [he]; unfold radius at hr; omega
  have he' : (2:ℝ)*Geometry.radius w.val ≤ m := by exact_mod_cast hrad
  have hh := hc w (by unfold extent; linarith only [ha,mul_le_mul_of_nonneg_left he' ha.le])
  have ht := embed_free add p x hs (Geometry.center m) w
  rw [hw, at_center] at ht
  rw [he] at hh
  have hs' : δ ≤ extent n m := by unfold extent; linarith
  linarith only [ht, hh, h2, div_le_div_of_nonneg_left hP hδ hs']

def W (K : ℝ) (x y : Torus n s) := K / rad x y

def size (K : ℝ) (s : ℕ) := 26*(2*K)^2 * (side s : ℝ)

theorem W_square (hk : 0 < K) (x : Torus n s) :
    mesh n ^ 3 * (∑ y, W K x y ^ 2) ≤ size K s := by
  refine square_sum x _ (C := 2*K) (fun y => div_nonneg hk.le (rad_pos _ _).le) (fun y => ?_)
  exact (mul_le_mul_of_nonneg_left (distance_rad x y)
    (div_nonneg hk.le (rad_pos _ _).le)).trans_eq (by have := rad_pos x y; field_simp)

theorem W_symm (K : ℝ) (x y : Torus n s) : W K x y = W K y x := by
  rw [W,W,rad,rad,r_symm]

theorem kernel_even (n : ℕ) (x : Site) : green n (-x) = green n x := by
  unfold green
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib, Real.cos_neg]

/-- At half periods the two shortest representatives can differ by the
choice of sign separately on each axis. We only compare nearby points
through the lift, so no convention at a half period is required. -/
theorem reverse_cutoff (hk : 0 < K) (hδ : 0 < δ) (hd : δ ≤ mesh n * m)
    (hs : extent n m ≤ 1/2) (x y : Torus n s)
    {r : ℕ} {v : Torus n s → ℝ} (h : Column y r K v) (hr : δ ≤ extent n r) :
    v x ≤ green n (lift x y) + 2*K/δ := by
  have ha := mesh_pos n
  rcases le_or_gt (radius x y) m with hy|hy
  · have hs' : (2:ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
    have hb : 2 * radius x y < period n s := by
      have h1 : (radius x y:ℝ) ≤ m := by exact_mod_cast hy
      have h2 : 2 * (radius x y:ℝ) < period n s := by
        apply lt_of_mul_lt_mul_left _ ha.le
        rw [mesh_period]
        unfold extent at hs
        linarith only [hs',ha,hs,mul_le_mul_of_nonneg_left h1 ha.le]
      exact_mod_cast h2
    have he : lift y x = -lift x y := by
      ext i
      have hxi : (lift x y i).natAbs ≤ radius x y :=
        Finset.le_sup (f := fun j => (lift x y j).natAbs) (Finset.mem_univ _)
      rw [lift, Pi.neg_apply, ZMod.valMinAbs_spec]
      exact ⟨by simp [lift], by simp only [Set.mem_Ioc]; omega⟩
    simpa only [he,kernel_even] using h.compare hk hδ hr x
  have hh : δ ≤ rad y x := by
    rw [rad, r_symm]
    unfold extent
    exact hd.trans (mul_le_mul_of_nonneg_left (by
      have he : (m:ℝ) ≤ radius x y := by exact_mod_cast hy.le
      linarith) ha.le)
  have hub := (h.majorant hk x).trans (div_le_div_of_nonneg_left hk.le hδ hh)
  rw [mul_div_assoc]
  linarith only [hub,Free.nonnegative n (lift x y),div_pos hk hδ]

end Infrared

end QuarticField
end
