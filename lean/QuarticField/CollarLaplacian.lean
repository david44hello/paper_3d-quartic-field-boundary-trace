-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinnedBarrier

@[expose] public section
noncomputable section
open Filter
open scoped Classical
namespace QuarticField.Surface
open QuarticField.Geometry Finset

/-- Write the two radii as z⁴ and w⁴. Both the tangent error of the
five-fourths power and the squared radial increment contain (w - z)². -/
private theorem fourth_gap {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hle : w ≤ 2*z) :
    (w^4-z^4)^2 ≤ 60*z^3 * (w^5-z^5 - 5/4*z*(w^4-z^4)) := by
  let Q := w^3 + w^2*z + w*z^2 + z^3
  let P := 4*w^3 + 3*w^2*z + 2*w*z^2 + z^3
  have hQ : Q ≤ 15*z^3 := by
    calc
      _ ≤ (2*z)^3 + (2*z)^2*z + 2*z*z^2 + z^3 := by unfold Q; gcongr
      _ = _ := by ring
  have hP : Q ≤ P := by
    unfold Q P
    linarith only [pow_nonneg hw 3, mul_nonneg (sq_nonneg w) hz, mul_nonneg hw (sq_nonneg z)]
  calc
    _ = (w-z)^2 * (Q*Q) := by unfold Q; ring
    _ ≤ (w-z)^2 * (15*z^3 * P) := mul_le_mul_of_nonneg_left
      (mul_le_mul hQ hP (by unfold Q; positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold P; ring

private theorem root_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem root_five {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4 : ℝ)) ^ 5 = x ^ (5/4 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- Strong convexity in tangent form. This range includes a comparison
between any two radii in the interval [d/2, 3d/2]. -/
theorem collar_rpow_tangent {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hle : y ≤ 16*d) :
    1/60 * d ^ (-(3/4 : ℝ)) * (y-d)^2 ≤
      y ^ (5/4 : ℝ) - d ^ (5/4 : ℝ) - 5/4 * d ^ (1/4 : ℝ) * (y-d) := by
  have hz := Real.rpow_pos_of_pos hd (1/4 : ℝ)
  have hw := Real.rpow_nonneg hy (1/4 : ℝ)
  have hroot : y ^ (1/4 : ℝ) ≤ 2 * d ^ (1/4 : ℝ) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (4 : ℕ) ≠ 0)
    rw [mul_pow, root_four hd.le, root_four hy] at hh
    linarith only [hh, hle]
  have h := fourth_gap hz.le hw hroot
  rw [root_four hy, root_four hd.le, root_five hy, root_five hd.le] at h
  have he : (d ^ (1/4 : ℝ)) ^ 3 * d ^ (-(3/4 : ℝ)) = 1 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    norm_num
  apply le_of_mul_le_mul_left _ (show 0 < 60 * (d ^ (1/4 : ℝ)) ^ 3 by positivity)
  refine le_trans (le_of_eq ?_) h
  calc
    _ = ((d ^ (1/4 : ℝ)) ^ 3 * d ^ (-(3/4 : ℝ))) * (y-d)^2 := by ring
    _ = _ := by rw [he, one_mul]

/-- Concavity of the profile with its quadratic remainder, inside the cap. -/
theorem collarProfile_tangent {r d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hle : y ≤ 16*d)
    (hdr : d ≤ r) (hyr : y ≤ r) :
    collarProfile r y ≤ collarProfile r d + (1 - 5/4 * d ^ (1/4 : ℝ)) * (y-d) -
      1/60 * d ^ (-(3/4 : ℝ)) * (y-d)^2 := by
  simp only [collarProfile, min_eq_left hdr, min_eq_left hyr]
  linarith only [collar_rpow_tangent hd hy hle]

private theorem profile_error {r z y e : ℝ} (hr : r ≤ 1) (hz : 0 < z) (hy : 0 ≤ y)
    (hle : y ≤ 16*z) (hzr : z ≤ r) (hyr : y ≤ r) (he : |y-z| ≤ e) :
    collarProfile r y ≤ collarProfile r z + e := by
  have hsv : |1 - 5/4 * z ^ (1/4 : ℝ)| ≤ 1 := by
    have h := Real.rpow_le_one hz.le (hzr.trans hr) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [abs_le]
    constructor <;> linarith only [h, Real.rpow_nonneg hz.le (1/4 : ℝ)]
  have hs : (1 - 5/4 * z ^ (1/4 : ℝ)) * (y-z) ≤ e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hsv (abs_nonneg _)).trans ((one_mul _).trans_le he)
  exact (collarProfile_tangent hz hy hle hzr hyr).trans
    ((sub_le_self _ (by positivity)).trans (add_le_add le_rfl hs))

/-- One directional step. Compare the true distance y with the first-order
prediction d+v. The discarded quadratic remainder is nonnegative there. -/
private theorem profile_step {r d a v y e : ℝ} (ha : 0 < a) (hr : r ≤ 1)
    (hd : 2*a < d) (hdr : d < r/2) (hv : |v| ≤ a) (hy : |y-d| ≤ a)
    (he : |y-d-v| ≤ e) :
    collarProfile r y ≤ collarProfile r d + (1 - 5/4 * d ^ (1/4 : ℝ))*v -
      1/60 * d ^ (-(3/4 : ℝ)) * v^2 + e := by
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hz : 0 < d+v := by linarith
  have hzr : d+v ≤ r := by linarith
  have h := profile_error (z := d+v) (y := y) (e := e) hr hz (by linarith)
    (by linarith) hzr (by linarith) (by rw [← sub_sub]; exact he)
  have ht := collarProfile_tangent (d := d) (y := d+v) (by linarith)
    hz.le (by linarith) (by linarith) hzr
  rw [add_sub_cancel_left] at ht
  exact h.trans (add_le_add ht le_rfl)

private theorem profile_axis {r d a v y z e : ℝ} (ha : 0 < a) (hr : r ≤ 1)
    (hd : 2*a < d) (hdr : d < r/2) (hv : |v| ≤ a)
    (hy : |y-d| ≤ a) (hz : |z-d| ≤ a)
    (hey : |y-d-v| ≤ e) (hez : |z-d+v| ≤ e) :
    1/30 * d ^ (-(3/4 : ℝ)) * v^2 - 2*e ≤
      (collarProfile r d - collarProfile r y) + (collarProfile r d - collarProfile r z) := by
  have hp := profile_step ha hr hd hdr hv hy hey
  have hm := profile_step (v := -v) (e := e) ha hr hd hdr (by rwa [abs_neg]) hz
    (by rwa [sub_neg_eq_add])
  linarith only [hp, hm]

variable {n s : ℕ} {r C : ℝ} {d : Torus n s → ℝ}

/-- The local geometric input. Each coordinate of the same unit vector
predicts the two opposite increments to order mesh squared. -/
def CollarTaylor (d : Torus n s → ℝ) (r C : ℝ) : Prop :=
  ∀ x, 2 * mesh n < d x → d x < r/2 →
    ∃ g : Fin 3 → ℝ, (∑ i, g i ^ 2) = 1 ∧ ∀ i,
      |d (step x (i,true)) - d x - mesh n * g i| ≤ C * mesh n ^ 2 ∧
      |d (step x (i,false)) - d x + mesh n * g i| ≤ C * mesh n ^ 2

/-- Every one of the six steps has the same length, even at a period seam. -/
theorem collar_step_length (x : Torus n s) (i : Fin 3) (b : Bool) :
    distance (step x (i,b)) x = mesh n := by
  have h := step_diff x x i b
  have he : sqDist (step x (i,b)) x = mesh n ^ 2 := by
    cases b <;> simp [sq_self, axis, one_lift, neg_lift] at h <;> exact h
  rw [distance, he, Real.sqrt_sq (mesh_pos n).le]

private theorem normal_component {g : Fin 3 → ℝ} (hg : (∑ i, g i ^ 2) = 1)
    (i : Fin 3) : |g i| ≤ 1 := by
  have h : g i ^ 2 ≤ 1 := (single_le_sum (f := fun j => g j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hg
  nlinarith only [h, sq_abs (g i), sq_nonneg (|g i| - 1)]

/-- The Laplacian in counting-measure units on the actual torus. The
two tangent errors on each axis give the coefficient 1/30. The six
distance errors cost at most 6C after division by the cell volume. -/
theorem collar_laplacian (hr : r ≤ 1) (tay : CollarTaylor d r C)
    (lip : ∀ x, 2 * mesh n < d x → d x < r/2 →
      ∀ (i : Fin 3) (b : Bool), |d (step x (i,b)) - d x| ≤ mesh n)
    (x : Torus n s) (hd : 2 * mesh n < d x) (hdr : d x < r/2) :
    (1/30 * (d x) ^ (-(3/4 : ℝ)) - 6*C) * mesh n ^ 3 ≤
      Infrared.L (interaction n adj) (fun j => collarProfile r (d j)) x := by
  have ha := mesh_pos n
  obtain ⟨g,hg,he⟩ := tay x hd hdr
  have hv (i) : |mesh n * g i| ≤ mesh n := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (normal_component hg i) ha.le).trans_eq (mul_one _)
  have h := sum_le_sum (s := Finset.univ) fun i _ =>
    profile_axis ha hr hd hdr (hv i) (lip x hd hdr i true) (lip x hd hdr i false)
      (he i).1 (he i).2
  rw [Infrared.L, bond_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ha.le)
  simp only [sum_sub_distrib, mul_pow, ← mul_sum, hg, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Global Lipschitz control of distance already gives the axial bound
required in the local computation. -/
theorem collar_laplacian_of_distance (hr : r ≤ 1) (tay : CollarTaylor d r C)
    (lip : ∀ i j, |d i - d j| ≤ distance i j) :
    ∀ i, 2 * mesh n < d i → d i < r/2 →
      (1/30 * (d i) ^ (-(3/4 : ℝ)) - 6*C) * mesh n ^ 3 ≤
        Infrared.L (interaction n adj) (fun j => collarProfile r (d j)) i :=
  collar_laplacian hr tay fun x _ _ i b =>
    (lip _ _).trans_eq (collar_step_length x i b)

/-- The geometric barrier, including its values on the pinned sites,
now follows from the distance data and local Taylor control. -/
theorem discreteBarrier_of_taylor {m ρ : Torus n s → ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hr' : r ^ (1/4 : ℝ) ≤ 1/2)
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ i j, |d i - d j| ≤ distance i j)
    (hp : ∀ i, m i = 0 → 2 * mesh n < d i) (hρ : ∀ i, ρ i = min 1 (d i + mesh n))
    (tay : CollarTaylor d r C) :
    DiscreteBarrier m ρ (fun i => collarProfile r (d i)) (r/4) (r/2) (1/30) (6*C) :=
  discreteBarrier_of_distance d hr hr1 hr' hd hl hp hρ (by norm_num)
    (collar_laplacian_of_distance hr1 tay hl)

/-- The exact barrier input to both pinned_collar and rows_from_barrier.
A Taylor bound on any fixed positive tube suffices. Shrink the tube once,
independently of the subsequent mesh index, to control the capped profile. -/
theorem barriers_of_taylor {m ρ d : ∀ n, Torus n s → ℝ}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ (∀ j, |d n i - d n j| ≤ distance i j) ∧
      (m n i = 0 → 2 * mesh n < d n i) ∧ ρ n i = min 1 (d n i + mesh n))
    (hr : 0 < r) (hc : 0 ≤ C) (tay : ∀ᶠ n in atTop, CollarTaylor (d n) r C) :
    ∃ δ t κ E : ℝ, 0 < δ ∧ 0 < t ∧ 0 < κ ∧ 0 ≤ E ∧
      ∀ᶠ n in atTop, ∃ b, DiscreteBarrier (m n) (ρ n) b δ t κ E := by
  have h := Cut.mesh_small.rpow_const (p := (1/4 : ℝ)) (by right; norm_num)
  rw [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] at h
  obtain ⟨j,hj,hj'⟩ := ((Cut.mesh_small.eventually (gt_mem_nhds (lt_min hr zero_lt_one))).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have ha := mesh_pos j
  have har := hj.trans_le (min_le_left _ _)
  have ha1 := hj.trans_le (min_le_right _ _)
  refine ⟨mesh j/4, mesh j/2, 1/30, 6*C, by positivity, by positivity, by norm_num,
    by positivity, ?_⟩
  filter_upwards [hd, tay] with n hn ht
  have ht' : CollarTaylor (d n) (mesh j) C :=
    fun x hx he => ht x hx (he.trans (by linarith only [har]))
  exact ⟨_, discreteBarrier_of_taylor ha ha1.le hj'.le (fun i => (hn i).1)
    (fun i => (hn i).2.1) (fun i => (hn i).2.2.1) (fun i => (hn i).2.2.2) ht'⟩

end QuarticField.Surface
end
