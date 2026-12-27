-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalPenalty

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Real

theorem combine_loss {k t c K B g : ℝ} (hk : 0 < k) (ht : 0 < t) (hsmall : t ≤ 1/k)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h : c/t - K*k - k * (B*(1 + (log (5/k) - log t))) ≤ g) :
    let M := K + B*(1+log 5)
    c/t - M*k - M*k*(1 + log (1/(k*t))) ≤ g := by
  let M := K + B*(1+log 5)
  have hq : 0 ≤ log (1/(k*t)) := by
    apply log_nonneg
    rw [le_div_iff₀ (mul_pos hk ht), one_mul, mul_comm]
    exact (le_div_iff₀ hk).mp hsmall
  have hz : 0 ≤ M - B := by
    unfold M
    linarith only [hK, mul_nonneg hB (log_nonneg (show (1:ℝ) ≤ 5 by norm_num))]
  have hl : log (5/k) - log t = log 5 + log (1/(k*t)) := by
    rw [log_div (by norm_num) hk.ne', one_div, log_inv, log_mul hk.ne' ht.ne']
    ring
  rw [hl] at h
  have he := mul_nonneg (mul_nonneg hz hk.le) (add_nonneg zero_le_one hq)
  unfold M at he
  dsimp only
  linarith only [h, he, mul_nonneg hk.le hB]

variable {n s r : ℕ} {p : Parameters} {m ρ : Torus n s → ℝ}

theorem lower_before_loss (x y : Torus n s) (w : Box r) (hw : w.val = lift x y)
    {k c K : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (hK : 0 ≤ K)
    (he : 1/k ≤ extent n r) (hy : distance x y + mesh n ≤ (1/4)/k)
    (hj : mesh n * (radius w.val : ℝ) ≤ extent n r / 2 →
      green n w.val - cubePair p n r (Geometry.center r) w ≤ K / extent n r)
    (hg : mesh n * (radius w.val : ℝ) ≤ 1 →
      c / (mesh n * (radius w.val : ℝ) + mesh n) ≤ green n w.val) :
    c / (distance x y + mesh n) - K*k ≤ cubePair p n r (Geometry.center r) w := by
  have hk' := zero_lt_one.trans_le hk
  have hd : mesh n * (radius w.val : ℝ) ≤ distance x y := by rw [hw]; exact radius_distance x y
  have ha := mesh_pos n
  have he1 : 1/k ≤ 1 := (div_le_self zero_le_one hk)
  rw [show (1/4 : ℝ)/k = 1/k / 4 by ring] at hy
  have hpos : 0 ≤ 1/k := by positivity
  have h1 := hj (by linarith only [hd, ha, hy, he, hpos])
  have h2 := hg (by linarith)
  have h3 : K / extent n r ≤ K*k :=
    (div_le_div_of_nonneg_left hK (by positivity) he).trans_eq (by simp)
  have h4 := div_le_div_of_nonneg_left hc.le
    (show 0 < mesh n * (radius w.val : ℝ) + mesh n by positivity) (add_le_add hd le_rfl)
  linarith only [h1,h2,h3,h4]

/-- Short-range half of Lemma 4.3 from the cited small-box estimates,
the unpenalized pointwise bound and the surface ball bound. The estimate
in fact also applies at sites off the surface. -/
theorem uniform_lower (spin : Inputs.PairInequalities) (add : Inputs.AddBonds)
    (small : Inputs.SmallCubes p) (free : Inputs.GreenLower)
    {s : ℕ} {m ρ : ∀ n, Torus n s → ℝ} {c D C : ℝ} (hD : 0 ≤ D)
    (hg : ∀ᶠ n in atTop, PairControl p n s C)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D) :
    ∃ k₀ b η : ℝ, 0 < k₀ ∧ 0 < b ∧ 0 < η ∧ ∀ k ≥ k₀, ∀ᶠ n in atTop,
      ∀ x y : Torus n s, distance x y + mesh n ≤ η/k →
        b / (distance x y + mesh n) ≤ torusPair p (m n) k x y := by
  obtain ⟨δ,K,hδ,hK,hj⟩ := small
  obtain ⟨b,hb,hf⟩ := free
  let B := 8*C^2*D
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨η,hη,hη',he⟩ := short_range b (K+B*(1+log 5)) hb
  refine ⟨max 4 (2/δ), b/2, η, by positivity, by positivity, hη, ?_⟩
  intro k hk
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := by linarith
  have hk' : 0 < k := by linarith
  have hkδ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hk)
  filter_upwards [hg,geom,Cut.mesh_small.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 1/k))] with n hn h hn'
  intro x y hxy
  have ha := mesh_pos n
  have ht : 0 < distance x y + mesh n := add_pos_of_nonneg_of_pos (sqrt_nonneg _) ha
  have hy := hxy.trans (div_le_div_of_nonneg_right hη'.le hk'.le)
  have hy' := hy.trans (div_le_div_of_nonneg_right (by norm_num : (1/4:ℝ) ≤ 1) hk'.le)
  obtain ⟨r,hr,hr'⟩ := choose_extent hn'.le
  rw [← mul_div_assoc, mul_one] at hr'
  have hd : extent n r ≤ δ := hr'.trans ((div_le_iff₀ hk').mpr (by linarith))
  have hr2 : extent n r ≤ 1/2 := hr'.trans ((div_le_iff₀ hk').mpr (by linarith))
  obtain ⟨w,hw,hw'⟩ := chart_range x y (hy'.trans hr)
  have hpre := lower_before_loss x y w hw' hk1 hb hK hr hy (hj n r hd w) (hf n w.val)
  have hl := cube_loss spin add h hn hk' hr2 hr' x w (by rwa [hw])
  have hp := embed_pair add p (m n) k x hr2 (Geometry.center r) w
  dsimp only at hl
  rw [hw] at hl
  rw [at_center, hw] at hp
  refine he k _ _ hk' ht hxy (combine_loss hk' ht hy' hK hB ?_)
  unfold B
  linarith only [hl, hp, hpre]

end Surface

end QuarticField
end
