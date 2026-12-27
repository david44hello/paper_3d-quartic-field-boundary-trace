-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FaceFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Free
open QuarticField.Geometry

theorem shift_neighbor (x : Site) (i : Fin 3) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    adj x (shift x i k) := by
  refine ⟨i, ?_, fun j hj => by simp [shift,hj]⟩
  rcases hk with rfl|rfl <;> simp [shift, sub_eq_add_neg]

/-- Outside a cube centered at the pole a positive supremum cannot
exceed the maximum on the shell. There is no outer boundary. -/
theorem outside_cube (n r : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ z : Site, radius z = r → green n z ≤ M)
    (z : Site) (hz : r ≤ radius z) : green n z ≤ M := by
  let S := green n '' {v : Site | r ≤ radius v}
  let u := sSup S
  have le (x : Site) (hx : r ≤ radius x) : green n x ≤ u := by
    refine le_csSup (s := S) ⟨green n 0, ?_⟩ ⟨x,hx,rfl⟩
    rintro _ ⟨y,_,rfl⟩
    exact (le_abs_self _).trans (bound n y)
  apply (le z hz).trans
  by_contra! h
  have ha := mesh_pos n
  have hu := hm.trans_lt h
  let B := 6*u/(mesh n ^ 2+6)
  have hp : 0 < mesh n^2 + 6 := by positivity
  have hB : B < u := by
    unfold B
    rw [div_lt_iff₀ hp]
    linarith only [mul_pos hu (pow_pos ha 2)]
  have hsup : u ≤ max M B := by
    apply csSup_le (show S.Nonempty from ⟨green n z,z,hz,rfl⟩)
    rintro _ ⟨y,hy,rfl⟩
    change r ≤ radius y at hy
    rcases hy.eq_or_lt with he|ht
    · exact le_max_of_le_left (hb y he.symm)
    have hy0 : y ≠ 0 := by rintro rfl; simp [radius] at ht
    have hn (i : Fin 3) (k) (hk : k = 1 ∨ k = -1) : green n (shift y i k) ≤ u := by
      have hh := Critical.radius_neighbor (adj_symm (shift_neighbor y i k hk))
      exact le _ (by omega)
    apply le_max_of_le_right
    rw [show B = 6*u/(mesh n ^ 2+6) from rfl, le_div_iff₀' hp, equation,
      ite_eq_right hy0, zero_add]
    exact (Finset.sum_le_sum fun i _ => add_le_add (hn i 1 (.inl rfl)) (hn i (-1) (.inr rfl))).trans_eq
      (by simp; ring)
  exact (max_lt h hB).not_ge hsup

end Free

namespace Infrared
open QuarticField.Geometry
variable {n s m : ℕ} {K δ : ℝ}

/-- Transfer the central estimate of a thin cube to every point of a
fixed lattice shell, then to its exterior by the maximum principle. -/
theorem green_far (hk : 0 < K) (hδ : 0 < δ)
    (hm : δ ≤ mesh n * m) (hs : extent n m ≤ 1/2)
    (h : ∀ x : Torus n s, ∃ v, Column x m K v) :
    ∀ z : Site, m/2 ≤ Geometry.radius z → green n z ≤ 3*K/δ := by
  refine Free.outside_cube n _ (by positivity) ?_
  intro z hz
  have ha := mesh_pos n
  have hl : (2:ℝ) ≤ side s := by exact_mod_cast (show 2 ≤ side s by unfold side; omega)
  have hr : 2*Geometry.radius z < period n s := by
    have hcast : (2:ℝ) * Geometry.radius z < period n s := by
      apply lt_of_mul_lt_mul_left _ ha.le
      rw [mesh_period]
      have hx : (Geometry.radius z:ℝ) ≤ m := by
        exact_mod_cast (show Geometry.radius z ≤ m by omega)
      unfold extent at hs
      linarith only [hs,ha,hl,mul_le_mul_of_nonneg_left hx ha.le]
    exact_mod_cast hcast
  let x := Critical.wrap n s z
  have he : lift x 0 = z := by
    have hx : Critical.coord x = z := Critical.unroll (fun _ => rfl) hr
    simpa only [lift, Pi.zero_apply, sub_zero, Critical.coord, funext_iff] using hx
  obtain ⟨v,hv⟩ := h x
  have h0 : radius x 0 = m/2 := by rw [radius, he, hz]
  have hr1 : 2*(radius x 0 : ℝ) ≤ m := by
    exact_mod_cast (show 2*radius x 0 ≤ m by omega)
  have hr2 : (m:ℝ) ≤ 2*((radius x 0 : ℝ) + 1) := by
    exact_mod_cast (show m ≤ 2*(radius x 0 + 1) by omega)
  have hnear := hv.near 0 (by unfold extent; linarith [mul_le_mul_of_nonneg_left hr1 ha.le])
  rw [he] at hnear
  have hu : δ/2 ≤ rad x 0 := by
    unfold rad extent
    linarith [mul_le_mul_of_nonneg_left hr2 ha.le]
  have ht : δ ≤ extent n m := by unfold extent; linarith
  have hf : K/(δ/2) = 2*K/δ := by ring
  have hj : 3*K/δ = K/δ + 2*K/δ := by ring
  linarith only [(abs_le.mp hnear).2, hv.majorant hk 0, hf, hj,
    div_le_div_of_nonneg_left hk.le hδ ht,
    div_le_div_of_nonneg_left hk.le (by positivity : 0 < δ/2) hu]

end Infrared

end QuarticField
end
