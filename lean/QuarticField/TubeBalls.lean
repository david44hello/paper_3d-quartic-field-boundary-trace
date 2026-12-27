-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Deficit
public import QuarticField.AreaSplit
public import QuarticField.SampleSmooth

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology ENNReal
namespace QuarticField.Surface
open QuarticField.Geometry Finset

variable {n s : ℕ} {C : ℝ} {d ρ : Torus n s → ℝ}

/-- Cell volume in the intersection of a periodic ball and the tube of width u. -/
def tubeVolume (d : Torus n s → ℝ) (y : Torus n s) (r u : ℝ) :=
  ∑ _x ∈ univ.filter (fun x => d x ≤ u ∧ distance y x ≤ r), mesh n ^ 3

def TubeBound (d : Torus n s → ℝ) (C : ℝ) : Prop :=
  ∀ (y : Torus n s) (r u : ℝ), mesh n ≤ u → u ≤ r → r ≤ R s →
    tubeVolume d y r u ≤ C * r ^ 2 * u

/-- Count the shortest lifts in an integer cube. This includes the central cell. -/
theorem cubic_ball (y : Torus n s) {r : ℝ} (hr : mesh n ≤ r) :
    (∑ _x ∈ univ.filter (fun x => distance y x ≤ r), mesh n ^ 3) ≤ 27 * r ^ 3 := by
  have ha := mesh_pos n
  let N := ⌊r / mesh n⌋₊
  let T := univ.filter (fun x => distance y x ≤ r)
  have hmem (x) (hx : x ∈ T) : lift y x ∈ QuarticField.Geometry.cube N := by
    rw [QuarticField.Geometry.mem_cube]
    exact Nat.le_floor ((le_div_iff₀' ha).mpr ((radius_distance y x).trans (mem_filter.mp hx).2))
  have hc : T.card ≤ (2 * N + 1)^3 :=
    (card_le_card_of_injOn _ hmem (lift_inj y).injOn).trans_eq (QuarticField.Geometry.cube_card N)
  have hN : mesh n * (N : ℝ) ≤ r :=
    (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg (ha.le.trans hr) ha.le))
  have hb : mesh n * (↑(2 * N + 1) : ℝ) ≤ 3 * r := by
    push_cast
    linarith
  rw [sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ mesh n ^ 3 * (↑(2 * N + 1) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (pow_pos ha _).le
    _ ≤ (3 * r) ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb _
    _ = _ := by ring

/-- Finite Stieltjes summation on fourth roots. Cubic decay of the
reciprocal is summable against fourth-power sublevel growth. -/
private theorem inverse_cube {I : Type} [Fintype I] {m q : I → ℝ} {a b D E : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hD : 0 ≤ D) (hm : ∀ i, 0 ≤ m i)
    (hq : ∀ i, a ≤ q i) (total : ∑ i, m i ≤ E * b ^ 4)
    (sublevel : ∀ t, a ≤ t → t ≤ b → ballMass m q t ≤ D * t ^ 4) :
    (∑ i, m i / q i ^ 3) ≤ (E + 3 * D) * b := by
  have hb := ha.trans_le hab
  have inc : truncated m q 3 a - truncated m q 3 b ≤ 3 * D * b - 3 * D * a := by
    refine increments (univ.image q) (truncated m q 3) (fun t => 3 * D * t) hab ?_
    intro u v hu huv hv gap
    have h1 := ha.trans_le hu
    have h2 := h1.trans_le huv
    rw [layer 3 u v huv (fun i => gap _ (mem_image_of_mem q (mem_univ i)))]
    have hn := sub_nonneg.mpr (one_div_le_one_div_of_le
      (pow_pos h1 3) (pow_le_pow_left₀ h1.le huv 3))
    refine (mul_le_mul_of_nonneg_right (sublevel u hu (huv.trans hv)) hn).trans ?_
    have h : u ^ 4 * (1 / u ^ 3 - 1 / v ^ 3) ≤ 3 * v - 3 * u := by
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (v - u))
        (show 0 ≤ 3 * v ^ 2 + 2 * u * v + u ^ 2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hD]
  have last : truncated m q 3 b ≤ E * b := by
    calc
      _ ≤ ∑ i, m i / b ^ 3 := sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (hm i) (pow_pos hb 3)
          (pow_le_pow_left₀ hb.le (le_max_left _ _) _)
      _ ≤ E * b := by
        rw [← Finset.sum_div, div_le_iff₀ (pow_pos hb _)]
        exact total.trans_eq (by ring)
  simp only [truncated, max_eq_right (hq _)] at inc
  unfold truncated at last
  linarith only [inc, last, mul_nonneg hD ha.le]

private theorem root_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx,
    show (1/4 : ℝ) * (↑(4:ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private theorem capped_weight {x : ℝ} (hx : 0 < x) :
    (min 1 x) ^ (-(3/4 : ℝ)) ≤ 1 + 1 / (x ^ (1/4 : ℝ)) ^ 3 := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, Real.one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h, Real.rpow_neg hx.le, one_div, ← Real.rpow_mul_natCast hx.le,
      show (1/4 : ℝ) * (↑(3:ℕ) : ℝ) = 3/4 by norm_num]
    exact le_add_of_nonneg_left zero_le_one

/-- Before weakening to quadratic growth, keep the extra quarter power
from the tubular estimate. The extra cubic term accounts for the cap at one. -/
theorem TubeBound.weighted (tube : TubeBound d C) (hC : 0 ≤ C)
    (hd : ∀ x, 0 ≤ d x) (hρ : ∀ x, ρ x = min 1 (d x + mesh n))
    (y : Torus n s) (r : ℝ) (hr : mesh n ≤ r) (hR : r ≤ R s) :
    ballMass (weight ρ) (fun x => distance y x + mesh n) r ≤
      27 * r ^ 3 + (27 + 3 * C) * r ^ 2 * r ^ (1/4 : ℝ) := by
  have ha := mesh_pos n
  have hp := ha.trans_le hr
  let m (x : Torus n s) := if distance y x + mesh n ≤ r then mesh n ^ 3 else 0
  let q (x : Torus n s) := (d x + mesh n) ^ (1/4 : ℝ)
  have hm (x) : 0 ≤ m x := by unfold m; split <;> positivity
  have hq (x) : mesh n ^ (1/4 : ℝ) ≤ q x :=
    Real.rpow_le_rpow ha.le (le_add_of_nonneg_left (hd x)) (by norm_num)
  have total : ∑ x, m x ≤ 27 * r ^ 3 := by
    refine le_trans ?_ (cubic_ball y hr)
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    unfold m
    split
    · rename_i hx
      rw [ite_eq_left (show distance y x ≤ r by linarith)]
    · split <;> positivity
  have sublevel (t : ℝ) (ht : mesh n ^ (1/4 : ℝ) ≤ t) (ht' : t ≤ r ^ (1/4 : ℝ)) :
      ballMass m q t ≤ C * r ^ 2 * t ^ 4 := by
    have hu : mesh n ≤ t ^ 4 :=
      (root_four ha.le).symm.le.trans (pow_le_pow_left₀ (by positivity) ht 4)
    have ht0 : 0 ≤ t := (Real.rpow_nonneg ha.le _).trans ht
    have hv : t ^ 4 ≤ r := (pow_le_pow_left₀ ht0 ht' 4).trans_eq (root_four hp.le)
    refine le_trans ?_ (tube y r (t ^ 4) hu hv hR)
    rw [ballMass, tubeVolume, sum_filter, sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : q x ≤ t ∧ distance y x + mesh n ≤ r
    · have hdx : d x ≤ t ^ 4 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (add_nonneg (hd x) ha.le) _) hx.1 4
        rw [root_four (add_nonneg (hd x) ha.le)] at h1
        linarith
      rw [ite_eq_left hx.1, ite_eq_left (And.intro hdx (show distance y x ≤ r by linarith [hx.2]))]
      exact ite_eq_left hx.2 |>.le
    · have hz : (if q x ≤ t then m x else 0) = 0 := by
        by_cases h : q x ≤ t
        · simp [m, h, show ¬distance y x + mesh n ≤ r from fun h' => hx ⟨h,h'⟩]
        · simp [h]
      rw [hz]
      split <;> positivity
  have he : ∑ x, m x ≤ 27 * r ^ 2 * (r ^ (1/4 : ℝ)) ^ 4 := by
    rw [root_four hp.le]
    exact total.trans_eq (by ring)
  have h := inverse_cube (Real.rpow_pos_of_pos ha _)
    (Real.rpow_le_rpow ha.le hr (by norm_num : (0 : ℝ) ≤ 1/4))
    (by positivity : 0 ≤ C * r ^ 2) hm hq he sublevel
  calc
    _ ≤ ∑ x, (m x + m x / q x ^ 3) := by
      rw [ballMass, sum_filter]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : distance y x + mesh n ≤ r
      · rw [ite_eq_left hx, weight, hρ]
        have hh := mul_le_mul_of_nonneg_left (capped_weight (add_pos_of_nonneg_of_pos (hd x) ha))
          (pow_pos ha 3).le
        simpa only [m, q, ite_eq_left hx, mul_add, mul_one, ← mul_div_assoc] using hh
      · simp [m, hx]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add total (h.trans_eq (by ring))

def tubeBallConstant (s : ℕ) (C : ℝ) := 27 * R s + (27 + 3 * C) * R s ^ (1/4 : ℝ)

theorem tubeBallConstant_nonneg (s : ℕ) (hC : 0 ≤ C) : 0 ≤ tubeBallConstant s C := by
  have hR := zero_lt_one.trans_le (R_one s)
  unfold tubeBallConstant
  positivity

/-- The ball premise of `weightedRow_of_balls`, uniform in the mesh. -/
theorem TubeBound.balls (tube : TubeBound d C) (hC : 0 ≤ C)
    (hd : ∀ x, 0 ≤ d x) (hρ : ∀ x, ρ x = min 1 (d x + mesh n))
    (y : Torus n s) (r : ℝ) (hr : mesh n ≤ r) (hR : r ≤ R s) :
    ballMass (weight ρ) (fun x => distance y x + mesh n) r ≤ tubeBallConstant s C * r ^ 2 := by
  have hp := (mesh_pos n).trans_le hr
  refine (tube.weighted hC hd hρ y r hr hR).trans ?_
  calc
    _ = (27 * r + (27 + 3 * C) * r ^ (1/4 : ℝ)) * r ^ 2 := by ring
    _ ≤ _ := by unfold tubeBallConstant; gcongr

theorem weighted_balls_of_tubes {d ρ : ∀ n, Torus n s → ℝ} (hC : 0 ≤ C)
    (tube : ∀ᶠ n in atTop, TubeBound (d n) C)
    (hd : ∀ᶠ n in atTop, ∀ x, 0 ≤ d n x)
    (hρ : ∀ᶠ n in atTop, ∀ x, ρ n x = min 1 (d n x + mesh n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (y : Torus n s) (r : ℝ), mesh n ≤ r → r ≤ R s →
      ballMass (weight (ρ n)) (fun x => distance y x + mesh n) r ≤ B * r ^ 2 := by
  refine ⟨tubeBallConstant s C, tubeBallConstant_nonneg s hC, ?_⟩
  filter_upwards [tube, hd, hρ] with n ht hn hp using ht.balls hC hn hp

section Area
open Infrared SharpEnergy
variable {S : Set Space} {c A u r : ℝ}

/-- At any surface point, count the incident sites by the ambient lattice
cube of radius twice the tube width. -/
private theorem incidence (T : Finset (Torus n s)) (hu : mesh n ≤ u) (p : Space) :
    (∑ x ∈ T, (Metric.ball (position n s x) (2 * u)).indicator
      (fun _ => mesh n ^ 3) p) ≤ 1000 * u ^ 3 := by
  have ha := mesh_pos n
  have ht := ha.trans_le hu
  calc
    _ ≤ ∑ x : Torus n s, (Metric.ball (position n s x) (2 * u)).indicator
        (fun _ => mesh n ^ 3) p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        Set.indicator_nonneg (fun _ _ => by positivity) _
    _ = mesh n ^ 3 * ((univ.filter (fun x => position n s x ∈ Metric.ball p (2 * u))).card : ℝ) := by
      rw [mul_comm (mesh n ^ 3), ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [Set.indicator, Metric.mem_ball, dist_comm p]
    _ ≤ (5 * (2 * u)) ^ 3 := position_ball_count n s p (by linarith)
    _ = _ := by ring

/-- Double count the incidences between the sites of T and the surface.
Each site receives area at least c u². At any point of the surface only
O(u³) in cell volume can be incident. -/
theorem tube_patch_volume (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (hc : 0 < c)
    (hu : mesh n ≤ u)
    (lower : ∀ p ∈ S, c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u))
    (T : Finset (Torus n s)) (y : Space) {W : ℝ} (hW : 0 < W)
    (near : ∀ x ∈ T, ∃ p ∈ S, dist (position n s x) p ≤ u)
    (localize : ∀ x ∈ T, ∀ p ∈ S, dist p (position n s x) < 2 * u → p ∈ Metric.ball y W) :
    (∑ _x ∈ T, mesh n ^ 3) ≤ (1000 * A / c) * W ^ 2 * u := by
  have := AreaSplit.finite_surface hS area
  have ha := mesh_pos n
  have ht := ha.trans_le hu
  let σ := surfaceMeasure S
  let f (x : Torus n s) :=
    (Metric.ball (position n s x) (2 * u)).indicator (fun _ => mesh n ^ 3)
  have hi (x) (_ : x ∈ T) : Integrable (f x) σ :=
    (integrable_const _).indicator measurableSet_ball
  apply le_of_mul_le_mul_left _ (show 0 < c * u ^ 2 by positivity)
  calc
    _ ≤ ∫ p, ∑ x ∈ T, f x p ∂σ := by
      rw [mul_sum, integral_finsetSum _ hi]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨p, hp, hd⟩ := near x hx
      have sub : Metric.ball p u ⊆ Metric.ball (position n s x) (2 * u) := by
        intro t h
        rw [Metric.mem_ball] at h ⊢
        rw [dist_comm] at hd
        linarith [dist_triangle t p (position n s x)]
      unfold f
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((lower p hp).trans (measureReal_mono sub)) (by positivity)
    _ ≤ ∫ p, (Metric.ball y W).indicator (fun _ => 1000 * u ^ 3) p ∂σ := by
      refine integral_mono_ae (integrable_finsetSum _ hi)
        ((integrable_const _).indicator measurableSet_ball) ?_
      filter_upwards [AreaSplit.ae_surface hS] with p hp
      by_cases hy : p ∈ Metric.ball y W
      · rw [Set.indicator_of_mem hy]
        exact incidence T hu p
      · rw [Set.indicator_of_notMem hy]
        exact (sum_eq_zero fun x hx => Set.indicator_of_notMem
          (fun h => hy (localize x hx p hp (Metric.mem_ball.mp h))) _).le
    _ = σ.real (Metric.ball y W) * (1000 * u ^ 3) := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    _ ≤ A * W ^ 2 * (1000 * u ^ 3) :=
      mul_le_mul_of_nonneg_right (AreaSplit.area_real_le hA area y hW) (by positivity)
    _ = _ := by field_simp

/-- The chosen displacement has maximum norm at most the Euclidean
periodic distance. -/
private theorem lift_norm (x y : Torus n s) : ‖point n (lift y x)‖ ≤ distance y x := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ distance y x from Real.sqrt_nonneg _)]
  intro i
  have h : axis (y i - x i) ≤ distance y x := by
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun j => axis (y j - x j) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)
  have hz := congrArg (fun v : ℤ => (v : ℝ)) (Int.natCast_natAbs (lift y x i))
  simp only [Int.cast_abs, Int.cast_natCast] at hz
  rw [point, Real.norm_eq_abs, abs_mul, abs_of_pos (mesh_pos n), ← hz]
  exact h

/-- A lift of the ball centre that stays inside the chart coincides with
the canonical lift. This handles balls centred anywhere on the torus. -/
private theorem unroll_near {δ : ℝ}
    (chartRoom : Metric.thickening (3 * δ) S ⊆ QuarticField.chart s)
    (hδ : 0 < δ) {x y : Torus n s} {k : Site} (hk : Critical.wrap n s k = x)
    {p : Space} (hp : p ∈ S) (hx : dist (point n k) p ≤ δ)
    (hy : distance y x ≤ δ) :
    dist (position n s x) (position n s y) ≤ distance y x := by
  let j := k + lift y x
  have hj : Critical.wrap n s j = y := by
    subst x
    ext i
    simp [j, Critical.wrap, lift, add_sub_cancel]
  have hdist : dist (point n k) (point n j) ≤ distance y x := by
    rw [dist_comm, dist_eq_norm, show j = k + lift y x from rfl, Recenter.add,
      add_sub_cancel_left]
    exact lift_norm x y
  have hk' : point n k ∈ QuarticField.chart s :=
    chartRoom (Metric.mem_thickening_iff.mpr ⟨p, hp, by linarith⟩)
  have hj' : point n j ∈ QuarticField.chart s := by
    refine chartRoom (Metric.mem_thickening_iff.mpr ⟨p, hp, ?_⟩)
    rw [dist_comm] at hdist
    linarith [dist_triangle (point n j) (point n k) p]
  rw [← hk, ← hj, position, position, position_wrap hk', position_wrap hj', hj, hk]
  exact hdist

/-- Near the surface, a site admits a representative close to a surface
point. It need not be the preferred representative of that site. -/
def TubeProximity (S : Set Space) (d : Torus n s → ℝ) (δ : ℝ) : Prop :=
  ∀ x, d x ≤ δ → ∃ k : Site, Critical.wrap n s k = x ∧
    ∃ p ∈ S, dist (point n k) p ≤ d x

private theorem local_surface_ball {δ : ℝ} (hδ : 0 < δ)
    (chartRoom : Metric.thickening (3 * δ) S ⊆ QuarticField.chart s)
    (prox : TubeProximity S d δ) (y : Torus n s)
    (hu : u ≤ δ) (hur : u ≤ r) :
    ∃ z : Space, ∀ x, d x ≤ u → distance y x ≤ r →
      ∀ p ∈ S, dist p (position n s x) < 2 * u →
        p ∈ Metric.ball z ((3 + (side s : ℝ) / δ) * r) := by
  rcases le_total r δ with hr | hr
  · refine ⟨position n s y, ?_⟩
    intro x hd hx p _ hp
    obtain ⟨k, hk, q, hq, hdist⟩ := prox x (hd.trans hu)
    have hxy := unroll_near chartRoom hδ hk hq (hdist.trans (hd.trans hu)) (hx.trans hr)
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hx
    rw [Metric.mem_ball, add_mul]
    linarith [dist_triangle p (position n s x) (position n s y),
      show 0 ≤ (side s : ℝ) / δ * r by positivity]
  · refine ⟨0, ?_⟩
    intro x _ _ p hp _
    have hmem : p ∈ QuarticField.chart s :=
      chartRoom (Metric.mem_thickening_iff.mpr ⟨p, hp, by rw [dist_self]; positivity⟩)
    rw [QuarticField.chart, Metric.mem_ball] at hmem
    have hside : (side s : ℝ) ≤ (side s : ℝ) / δ * r := by
      calc
        _ = (side s : ℝ) / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
    rw [Metric.mem_ball, add_mul]
    linarith [dist_nonneg (x := p) (y := (0 : Space))]

/-- The first term handles widths above the local area scale by the
cubic estimate alone. The second is the incidence bound for thin tubes. -/
def tubeConstant (s : ℕ) (A c δ : ℝ) :=
  27 * R s / δ + (1000 * A / c) * (3 + (side s : ℝ) / δ) ^ 2

theorem tubeConstant_nonneg (s : ℕ) (hA : 0 ≤ A) (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tubeConstant s A c δ := by
  have hR := zero_lt_one.trans_le (R_one s)
  unfold tubeConstant
  positivity

theorem TubeBound.of_area (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ p ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u))
    (chartRoom : Metric.thickening (3 * δ) S ⊆ QuarticField.chart s)
    (prox : TubeProximity S d δ) :
    TubeBound d (tubeConstant s A c δ) := by
  intro y r u hu hur hR
  have ha := mesh_pos n
  have ht := ha.trans_le hu
  have hr := ht.trans_le hur
  have hR0 := hr.trans_le hR
  let T := univ.filter (fun x => d x ≤ u ∧ distance y x ≤ r)
  rcases le_total u δ with h | h
  · obtain ⟨z, hz⟩ := local_surface_ball hδ chartRoom prox y h hur
    have near : ∀ x ∈ T, ∃ p ∈ S, dist (position n s x) p ≤ u := by
      intro x hx
      have hdx := (mem_filter.mp hx).2.1
      obtain ⟨k, hk, p, hp, hd⟩ := prox x (hdx.trans h)
      have hk' : point n k ∈ QuarticField.chart s :=
        chartRoom (Metric.mem_thickening_iff.mpr ⟨p, hp, by linarith⟩)
      refine ⟨p, hp, ?_⟩
      rw [← hk, position, position_wrap hk']
      exact hd.trans hdx
    have loc (x) (hx : x ∈ T) := hz x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
    refine (tube_patch_volume hS hA area hc hu (fun p hp => lower p hp u ht h)
      T z (by positivity) near loc).trans ?_
    rw [tubeConstant, add_mul _ _ (r ^ 2), add_mul _ _ u]
    exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))
  · refine le_trans ?_ ((cubic_ball y (hu.trans hur)).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (fun x hx =>
        mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩) (fun _ _ _ => by positivity)
    rw [tubeConstant, add_mul, add_mul]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      27 * r ^ 3 = 27 * r / δ * r ^ 2 * δ := by field_simp
      _ ≤ 27 * R s / δ * r ^ 2 * u := by gcongr

private theorem chart_scale (hS : IsCompact S) (inside : S ⊆ QuarticField.chart s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ δ ∧ Metric.thickening (3 * w) S ⊆ QuarticField.chart s := by
  obtain ⟨ε, hε, hsub⟩ := hS.exists_thickening_subset_open Metric.isOpen_ball inside
  refine ⟨min δ (ε / 3), by positivity, min_le_left _ _, ?_⟩
  intro p hp
  obtain ⟨q, hq, hd⟩ := Metric.mem_thickening_iff.mp hp
  exact hsub (Metric.mem_thickening_iff.mpr ⟨q, hq, by linarith [min_le_right δ (ε / 3)]⟩)

/-- The interior chart supplies one common scale for all meshes. -/
theorem uniform_tubes (s : ℕ) (hS : IsCompact S) (inside : S ⊆ QuarticField.chart s)
    (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ p ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (d : Torus n s → ℝ),
      TubeProximity S d δ → TubeBound d C := by
  obtain ⟨w, hw, hle, room⟩ := chart_scale hS inside hδ
  refine ⟨tubeConstant s A c w, tubeConstant_nonneg s hA hc hw, ?_⟩
  intro n d prox
  exact TubeBound.of_area hS hA area hc hw
    (fun p hp t ht h => lower p hp t ht (h.trans hle)) room
    (fun x hx => prox x (hx.trans hle))

theorem weighted_balls_of_area (hS : IsCompact S) (inside : S ⊆ QuarticField.chart s)
    (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ p ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u))
    {d ρ : ∀ n, Torus n s → ℝ}
    (prox : ∀ᶠ n in atTop, TubeProximity S (d n) δ)
    (hd : ∀ᶠ n in atTop, ∀ x, 0 ≤ d n x)
    (hρ : ∀ᶠ n in atTop, ∀ x, ρ n x = min 1 (d n x + mesh n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (y : Torus n s) (r : ℝ), mesh n ≤ r → r ≤ R s →
      ballMass (weight (ρ n)) (fun x => distance y x + mesh n) r ≤ B * r ^ 2 := by
  obtain ⟨C, hC, h⟩ := uniform_tubes s hS inside hA area hc hδ lower
  exact weighted_balls_of_tubes hC (prox.mono fun n hn => h n _ hn) hd hρ

/-- Physical Euclidean distance from a periodic site to the surface.
The infimum runs over all lattice representatives, including across seams. -/
def periodicSurfaceDistance (S : Set Space) (x : Torus n s) : ℝ :=
  sInf {t : ℝ | ∃ k : Site, Critical.wrap n s k = x ∧ ∃ p ∈ S,
    t = Real.sqrt (∑ i, (point n k i - p i) ^ 2)}

theorem periodicSurfaceDistance_nonneg (h : S.Nonempty) (x : Torus n s) :
    0 ≤ periodicSurfaceDistance S x := by
  obtain ⟨p, hp⟩ := h
  refine le_csInf ⟨_, Critical.coord x, Critical.wrap_coord x, p, hp, rfl⟩ ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- At sufficiently small distances, every potentially minimizing lift is
in the chart. The argument also applies to any majorant of this distance. -/
theorem proximity_of_periodic (hS : IsCompact S) (hne : S.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (room : Metric.thickening (3 * δ) S ⊆ QuarticField.chart s)
    (hd : ∀ x, periodicSurfaceDistance S x ≤ d x) : TubeProximity S d δ := by
  intro x hx
  let z := position n s x
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne (continuous_const.dist continuous_id :
    Continuous (fun q => dist z q)).continuousOn
  refine ⟨Critical.coord x, Critical.wrap_coord x, p, hp, ?_⟩
  have bound : min (3 * δ) (dist z p) ≤ periodicSurfaceDistance S x := by
    refine le_csInf ⟨_, Critical.coord x, Critical.wrap_coord x, p, hp, rfl⟩ ?_
    rintro _ ⟨k, hk, q, hq, rfl⟩
    have he : dist (point n k) q ≤ Real.sqrt (∑ i, (point n k i - q i) ^ 2) := by
      refine (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i => ?_
      rw [Real.dist_eq]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact single_le_sum (f := fun j => (point n k j - q j) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ i)
    refine le_trans ?_ he
    rcases lt_or_ge (dist (point n k) q) (3 * δ) with ht | ht
    · have hmem := room (Metric.mem_thickening_iff.mpr ⟨q, hq, ht⟩)
      have hz : z = point n k := by
        unfold z
        rw [← hk, position, position_wrap hmem]
      rw [← hz]
      exact (min_le_right _ _).trans (hmin hq)
    · exact (min_le_left _ _).trans ht
  exact (min_le_iff.mp (bound.trans (hd x))).resolve_left (by linarith)

/-- In particular the tube count holds for the Euclidean periodic distance
and for any larger profile, without any extra covering hypothesis. -/
theorem uniform_tubes_periodic (s : ℕ) (hS : IsCompact S) (hne : S.Nonempty)
    (inside : S ⊆ QuarticField.chart s)
    (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ p ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (d : Torus n s → ℝ),
      (∀ x, periodicSurfaceDistance S x ≤ d x) → TubeBound d C := by
  obtain ⟨w, hw, hle, room⟩ := chart_scale hS inside hδ
  refine ⟨_, tubeConstant_nonneg s hA hc hw, fun n d hd => ?_⟩
  exact TubeBound.of_area hS hA area hc hw
    (fun p hp t ht h => lower p hp t ht (h.trans hle)) room
    (proximity_of_periodic hS hne hw room hd)

/-- Uniform weighted balls for the Euclidean periodic distance itself.
Only the two-sided surface growth and the interior chart are needed. -/
theorem weighted_balls_periodic (s : ℕ) (hS : IsCompact S) (hne : S.Nonempty)
    (inside : S ⊆ QuarticField.chart s)
    (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ p ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p u)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ (y : Torus n s) (r : ℝ), mesh n ≤ r → r ≤ R s →
      ballMass (weight (fun x => min 1 (periodicSurfaceDistance S x + mesh n)))
        (fun x => distance y x + mesh n) r ≤ B * r ^ 2 := by
  obtain ⟨C, hn, tube⟩ := uniform_tubes_periodic s hS hne inside hA area hc hδ lower
  refine ⟨_, tubeBallConstant_nonneg s hn, fun n => ?_⟩
  exact (tube n _ (fun _ => le_rfl)).balls hn (periodicSurfaceDistance_nonneg hne)
    (fun _ => rfl)

end Area

end QuarticField.Surface
end
