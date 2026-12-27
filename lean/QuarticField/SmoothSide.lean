-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SharpEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace QuarticField.SmoothSide
open QuarticField.SharpEnergy (Growth)

/-! ## Unit bumps -/

/-- A smooth bump supported in the ball of radius s, equal to one on half of it. -/
def bump (z : Space) (s : ℝ) (hs : 0 < s) : ContDiffBump z :=
  ⟨s / 2, s, half_pos hs, half_lt_self hs⟩

/-- The bump normalized to have unit Lebesgue integral. -/
def unit (z : Space) (s : ℝ) (hs : 0 < s) : Space → ℝ := (bump z s hs).normed volume

variable {z : Space} {s : ℝ} {hs : 0 < s}

theorem unit_nonneg (y : Space) : 0 ≤ unit z s hs y := (bump z s hs).nonneg_normed y

theorem unit_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unit z s hs) :=
  (bump z s hs).contDiff_normed

theorem unit_continuous : Continuous (unit z s hs) := (bump z s hs).continuous_normed

theorem unit_compact : HasCompactSupport (unit z s hs) := (bump z s hs).hasCompactSupport_normed

theorem unit_integrable : Integrable (unit z s hs) (volume : Measure Space) :=
  (bump z s hs).integrable_normed

theorem unit_integral : ∫ y, unit z s hs y = 1 := (bump z s hs).integral_normed

theorem unit_near {y : Space} (h : unit z s hs y ≠ 0) : dist y z < s := by
  have h1 : y ∈ Function.support ((bump z s hs).normed volume) := h
  rw [ContDiffBump.support_normed_eq] at h1
  exact h1

theorem unit_le (y : Space) : unit z s hs y ≤ 1 / s ^ 3 := by
  have h := (bump z s hs).normed_le_div_measure_closedBall_rIn (μ := volume) y
  have hv : (volume : Measure Space).real (Metric.closedBall z (bump z s hs).rIn) = s ^ 3 := by
    have h2 : (bump z s hs).rIn = s / 2 := rfl
    rw [h2, Measure.real, Real.volume_pi_closedBall z (half_pos hs).le,
      ENNReal.toReal_ofReal (by positivity)]
    simp [mul_div_cancel₀]
  rwa [hv] at h

/-- Mass of a unit bump in a ball of radius t. -/
theorem unit_ball (x : Space) {t : ℝ} (ht : 0 < t) :
    ∫ y in Metric.ball x t, unit z s hs y ≤ 8 * t ^ 3 / s ^ 3 := by
  have hv : (volume : Measure Space).real (Metric.ball x t) = (2 * t) ^ 3 := by
    rw [Measure.real, Real.volume_pi_ball x ht, ENNReal.toReal_ofReal (by positivity)]
    simp
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Space))
    (s := Metric.ball x t) (f := unit z s hs) (C := 1 / s ^ 3) measure_ball_lt_top
    (fun y _ => by rw [Real.norm_of_nonneg (unit_nonneg y)]; exact unit_le y)
  rw [hv] at h1
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  ring

theorem unit_ball_one (x : Space) (t : ℝ) :
    ∫ y in Metric.ball x t, unit z s hs y ≤ 1 :=
  (setIntegral_le_integral unit_integrable
    (Eventually.of_forall fun y => unit_nonneg y)).trans_eq unit_integral

theorem unit_ball_zero {x : Space} {t : ℝ} (h : t + s ≤ dist z x) :
    ∫ y in Metric.ball x t, unit z s hs y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  by_contra hne
  have h1 := unit_near hne
  have h2 : dist y x < t := hy
  have h3 := dist_triangle_left z x y
  linarith

/-- Averaging against a unit bump changes a function by at most its oscillation. -/
theorem unit_average {ψ : Space → ℝ} (hψ : Continuous ψ) {u ω : ℝ}
    (h : ∀ y, dist y z < s → |ψ y - u| ≤ ω) :
    |(∫ y, ψ y * unit z s hs y) - u| ≤ ω := by
  have h1 : Integrable (fun y => ψ y * unit z s hs y) (volume : Measure Space) :=
    (hψ.mul unit_continuous).integrable_of_hasCompactSupport unit_compact.mul_left
  have h2 : (∫ y, ψ y * unit z s hs y) - u = ∫ y, (ψ y - u) * unit z s hs y := by
    simp_rw [sub_mul]
    rw [integral_sub h1 (unit_integrable.const_mul u), integral_const_mul, unit_integral, mul_one]
  have h3 : Integrable (fun y => (ψ y - u) * unit z s hs y) (volume : Measure Space) := by
    simp_rw [sub_mul]
    exact h1.sub (unit_integrable.const_mul u)
  rw [h2]
  calc |∫ y, (ψ y - u) * unit z s hs y| ≤ ∫ y, |(ψ y - u) * unit z s hs y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, ω * unit z s hs y := by
        refine integral_mono h3.abs (unit_integrable.const_mul ω) fun y => ?_
        change |(ψ y - u) * unit z s hs y| ≤ ω * unit z s hs y
        rw [abs_mul, abs_of_nonneg (unit_nonneg y)]
        by_cases hy : unit z s hs y = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_right (h y (unit_near hy)) (unit_nonneg y)
    _ = ω := by rw [integral_const_mul, unit_integral, mul_one]

/-! ## Finite patches -/

/-- Integrals split over the fibres of a finite-valued measurable label. -/
theorem fiber_sum {μ : Measure Space} (J : SimpleFunc Space ℕ) {N : ℕ} (hJ : ∀ x, J x ≤ N)
    {h : Space → ℝ} (hh : Integrable h μ) :
    ∑ k ∈ Finset.range (N + 1), ∫ x in J ⁻¹' {k}, h x ∂μ = ∫ x, h x ∂μ := by
  rw [← integral_biUnion_finset (Finset.range (N + 1)) (fun k _ => J.measurableSet_fiber k) ?_
    (fun k _ => hh.integrableOn)]
  · have : (⋃ k ∈ Finset.range (N + 1), J ⁻¹' {k}) = univ := by
      refine eq_univ_of_forall fun x => ?_
      simp only [mem_iUnion]
      exact ⟨J x, Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ x)), rfl⟩
    rw [this, setIntegral_univ]
  · intro i _ j _ hij
    exact Disjoint.preimage _ (disjoint_singleton.mpr hij)

/-- A compact set is labelled by finitely many of its own points at distance below r. -/
theorem labels {K : Set Space} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (e : ℕ → Space) (N : ℕ) (J : SimpleFunc Space ℕ), (∀ k, e k ∈ K) ∧ (∀ x, J x ≤ N) ∧
      ∀ x ∈ K, dist x (e (J x)) < r := by
  have :Nonempty K := hne.to_subtype
  let e : ℕ → Space := fun k => (TopologicalSpace.denseSeq K k : Space)
  have hcov : K ⊆ ⋃ k, Metric.ball (e k) r := fun x hx => by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_dist_lt ⟨x, hx⟩ hr
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun k => Metric.isOpen_ball) hcov
  refine ⟨e, t.sup id, SimpleFunc.nearestPtInd e (t.sup id),
    fun k => (TopologicalSpace.denseSeq K k).2, fun x => SimpleFunc.nearestPtInd_le e _ x,
    fun x hx => ?_⟩
  obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.mp (ht hx)
  have h1 := SimpleFunc.edist_nearestPt_le e x (Finset.le_sup (f := id) hk)
  have h2 : edist (e (SimpleFunc.nearestPtInd e (t.sup id) x)) x ≤ edist (e k) x := h1
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h2
  rw [dist_comm]
  refine h2.trans_lt ?_
  rw [dist_comm]
  exact hkx

/-- The construction at one scale r, with all constants explicit. -/
theorem one_scale {σ : Measure Space} {A M c r : ℝ} (hσ : Growth σ A 0) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hc : 0 < c) (hr : 0 < r) {K U : Set Space} (hK : IsCompact K)
    (hne : K.Nonempty) {f : Space → ℝ} (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M)
    (hz : ∀ᵐ x ∂σ, x ∉ K → f x = 0)
    (hb : ∀ x ∈ K, ∃ y : Space, dist x y ≤ r ∧ Metric.closedBall y (c * r) ⊆ U) :
    ∃ g : Test, tsupport g ⊆ U ∧ tsupport g ⊆ Metric.cthickening ((1 + c) * r) K ∧
      (∀ (x : Space) (t : ℝ), 0 < t → (∫ y in Metric.ball x t, |g y|) ≤
        M * A * (3 + c) ^ 2 * (1 + 8 / c ^ 3) * t ^ 2) ∧
      ∀ ψ : Space → ℝ, Continuous ψ → ∀ ω : ℝ,
        (∀ x ∈ K, ∀ y, dist y x ≤ (2 + c) * r → |ψ y - ψ x| ≤ ω) →
        |(∫ y, ψ y * g y) - ∫ x, ψ x * f x ∂σ| ≤ ω * ∫ x in K, |f x| ∂σ := by
  have hcr : 0 < c * r := mul_pos hc hr
  obtain ⟨e, N, J, heK, hJN, hJ⟩ := labels hK hne hr
  choose z hz1 hz2 using fun k => hb (e k) (heK k)
  have :IsLocallyFiniteMeasure σ := hσ.locallyFinite
  have :IsFiniteMeasure (σ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hint : ∀ {h : Space → ℝ}, Continuous h → Integrable h (σ.restrict K) := fun hh =>
    hh.continuousOn.integrableOn_compact hK
  -- distance from a point to the centre of its bump
  have hdist : ∀ x ∈ K, dist x (z (J x)) < 2 * r := fun x hx => by
    have h1 := dist_triangle x (e (J x)) (z (J x))
    linarith [hJ x hx, hz1 (J x)]
  have hfib : ∀ k, ∀ᵐ x ∂((σ.restrict K).restrict (J ⁻¹' {k})), x ∈ K ∧ J x = k := fun k => by
    filter_upwards [ae_restrict_mem (J.measurableSet_fiber k),
      ae_restrict_of_ae (ae_restrict_mem hK.measurableSet)] with x h1 h2
    exact ⟨h2, h1⟩
  let a : ℕ → ℝ := fun k => ∫ x in J ⁻¹' {k}, f x ∂(σ.restrict K)
  let φ : ℕ → Space → ℝ := fun k => unit (z k) (c * r) hcr
  let g₀ : Space → ℝ := fun y => ∑ k ∈ Finset.range (N + 1), a k * φ k y
  have hsupp : tsupport g₀ ⊆ ⋃ k ∈ Finset.range (N + 1), Metric.closedBall (z k) (c * r) := by
    refine closure_minimal (fun y hy => ?_)
      (isClosed_biUnion_finset fun k _ => Metric.isClosed_closedBall)
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion₂.mpr ⟨k, hk, (unit_near (right_ne_zero_of_mul hne)).le⟩
  have hcomp : HasCompactSupport g₀ :=
    ((Finset.range (N + 1)).isCompact_biUnion fun k _ =>
      isCompact_closedBall (z k) (c * r)).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₀ :=
    ContDiff.sum fun k _ => contDiff_const.mul unit_contDiff
  let g : Test := ⟨g₀, hsm, hcomp, fun _ _ => trivial⟩
  have hg : ∀ y, g y = g₀ y := fun _ => rfl
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact hsupp.trans (iUnion₂_subset fun k _ => hz2 k)
  · refine hsupp.trans (iUnion₂_subset fun k _ y hy => ?_)
    refine Metric.mem_cthickening_of_dist_le y (e k) _ _ (heK k) ?_
    have h1 := dist_triangle_right y (e k) (z k)
    have h2 : dist y (z k) ≤ c * r := hy
    linarith [hz1 k]
  · intro x t ht
    have key : ∀ θ : ℝ, 0 ≤ θ → (∀ k, ∫ y in Metric.ball x t, φ k y ≤ θ) →
        (∫ y in Metric.ball x t, |g₀ y|) ≤ θ * (M * (A * (t + (2 + c) * r) ^ 2)) := by
      intro θ hθ hq
      set B : Set Space := Metric.ball x (t + (2 + c) * r) with hB
      have hi : Integrable (B.indicator fun u => |f u|) (σ.restrict K) :=
        (hint hf.abs).indicator Metric.isOpen_ball.measurableSet
      have hstep : ∀ k, |a k| * ∫ y in Metric.ball x t, φ k y ≤
          θ * ∫ u in J ⁻¹' {k}, B.indicator (fun u => |f u|) u ∂(σ.restrict K) := by
        intro k
        have hn : 0 ≤ ∫ u in J ⁻¹' {k}, B.indicator (fun u => |f u|) u ∂(σ.restrict K) :=
          integral_nonneg fun u => indicator_nonneg (fun _ _ => abs_nonneg _) u
        by_cases hk : t + c * r ≤ dist (z k) x
        · have h0 : ∫ y in Metric.ball x t, φ k y = 0 := unit_ball_zero hk
          rw [h0, mul_zero]
          exact mul_nonneg hθ hn
        · push Not at hk
          have h1 : |a k| ≤ ∫ u in J ⁻¹' {k}, B.indicator (fun u => |f u|) u ∂(σ.restrict K) := by
            refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
            filter_upwards [hfib k] with u hu
            have h2 : u ∈ B := by
              have h3 := hdist u hu.1
              rw [hu.2] at h3
              have h4 := dist_triangle u (z k) x
              rw [hB, Metric.mem_ball]
              linarith
            rw [indicator_of_mem h2]
          calc |a k| * ∫ y in Metric.ball x t, φ k y ≤ |a k| * θ :=
                mul_le_mul_of_nonneg_left (hq k) (abs_nonneg _)
            _ = θ * |a k| := mul_comm _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hθ
      have hmass : ∫ u, B.indicator (fun u => |f u|) u ∂(σ.restrict K) ≤
          M * (A * (t + (2 + c) * r) ^ 2) := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet]
        have h1 := norm_setIntegral_le_of_norm_le_const (μ := σ.restrict K) (s := B)
          (f := fun u => |f u|) (C := M) (measure_lt_top _ _) (fun u _ => by simpa using hfM u)
        refine (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hM))
        have hp : 0 < t + (2 + c) * r := by positivity
        exact ENNReal.toReal_le_of_le_ofReal (by positivity)
          ((Measure.restrict_le_self B).trans (hσ x _ hp.le hp))
      calc ∫ y in Metric.ball x t, |g₀ y|
          ≤ ∫ y in Metric.ball x t, ∑ k ∈ Finset.range (N + 1), |a k| * φ k y := by
            refine integral_mono
              (hsm.continuous.integrable_of_hasCompactSupport hcomp).abs.integrableOn
              (integrable_finsetSum _ fun k _ =>
                (unit_integrable.const_mul _).integrableOn) fun y => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (unit_nonneg y : 0 ≤ φ k y)]
        _ = ∑ k ∈ Finset.range (N + 1), |a k| * ∫ y in Metric.ball x t, φ k y := by
            rw [integral_finsetSum _ fun k _ => (unit_integrable.const_mul _).integrableOn]
            exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              θ * ∫ u in J ⁻¹' {k}, B.indicator (fun u => |f u|) u ∂(σ.restrict K) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = θ * ∫ u, B.indicator (fun u => |f u|) u ∂(σ.restrict K) := by
            rw [← Finset.mul_sum, fiber_sum J hJN hi]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass hθ
    simp_rw [hg]
    have hD : 0 ≤ M * A * (3 + c) ^ 2 := by positivity
    rcases le_total r t with h | h
    · refine (key 1 zero_le_one fun k => unit_ball_one x t).trans ?_
      have h1 : (t + (2 + c) * r) ^ 2 ≤ ((3 + c) * t) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        nlinarith
      calc 1 * (M * (A * (t + (2 + c) * r) ^ 2)) ≤ 1 * (M * (A * ((3 + c) * t) ^ 2)) := by gcongr
        _ = M * A * (3 + c) ^ 2 * 1 * t ^ 2 := by ring
        _ ≤ _ := by
          have : (0 : ℝ) ≤ 8 / c ^ 3 := by positivity
          gcongr
          linarith
    · refine (key (8 * t ^ 3 / (c * r) ^ 3) (by positivity) fun k => unit_ball x ht).trans ?_
      have h1 : (t + (2 + c) * r) ^ 2 ≤ ((3 + c) * r) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        nlinarith
      calc 8 * t ^ 3 / (c * r) ^ 3 * (M * (A * (t + (2 + c) * r) ^ 2))
          ≤ 8 * t ^ 3 / (c * r) ^ 3 * (M * (A * ((3 + c) * r) ^ 2)) := by gcongr
        _ = M * A * (3 + c) ^ 2 * (8 / c ^ 3) * t ^ 2 * (t / r) := by
          field_simp
        _ ≤ M * A * (3 + c) ^ 2 * (8 / c ^ 3) * t ^ 2 * 1 := by
          gcongr
          exact (div_le_one hr).mpr h
        _ ≤ _ := by
          rw [mul_one]
          gcongr
          linarith
  · intro ψ hψ ω hω
    have h1 : ∫ y, ψ y * g y = ∑ k ∈ Finset.range (N + 1), a k * ∫ y, ψ y * φ k y := by
      have h2 : ∀ y, ψ y * g y = ∑ k ∈ Finset.range (N + 1), a k * (ψ y * φ k y) := fun y => by
        rw [hg, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hi : ∀ k, Integrable (fun y => ψ y * φ k y) (volume : Measure Space) := fun k =>
        (hψ.mul unit_continuous).integrable_of_hasCompactSupport unit_compact.mul_left
      simp_rw [h2]
      rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have h3 : ∫ x, ψ x * f x ∂σ = ∑ k ∈ Finset.range (N + 1),
        ∫ x in J ⁻¹' {k}, ψ x * f x ∂(σ.restrict K) := by
      have hi : Integrable (fun x => ψ x * f x) (σ.restrict K) := hint (hψ.mul hf)
      rw [fiber_sum J hJN hi]
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [hz] with x hx hxK
      rw [hx hxK, mul_zero]
    rw [h1, h3, ← Finset.sum_sub_distrib, ← fiber_sum J hJN (hint hf.abs), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h4 : a k * (∫ y, ψ y * φ k y) - ∫ x in J ⁻¹' {k}, ψ x * f x ∂(σ.restrict K) =
        ∫ x in J ⁻¹' {k}, ((∫ y, ψ y * φ k y) - ψ x) * f x ∂(σ.restrict K) := by
      have hi : Integrable (fun x => ψ x * f x) (σ.restrict K) := hint (hψ.mul hf)
      simp_rw [sub_mul]
      rw [integral_sub ((hint hf).integrableOn.const_mul _) hi.integrableOn,
        integral_const_mul, mul_comm]
    rw [h4, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_
      ((hint hf.abs).integrableOn.const_mul _) ?_)
    · exact (hint ((continuous_const.sub hψ).mul hf)).abs.integrableOn
    · filter_upwards [hfib k] with x hx
      change |((∫ y, ψ y * φ k y) - ψ x) * f x| ≤ ω * |f x|
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (unit_average hψ fun y hy => hω x hx.1 y ?_) (abs_nonneg _)
      have h5 := hdist x hx.1
      rw [hx.2] at h5
      have h6 := dist_triangle_right y x (z k)
      linarith

/-! ## Existence of one-sided approximations -/

/-- One-sided smooth approximations of a surface test exist whenever surface
area has quadratic growth and U has interior balls of comparable radius near
every point of the support on S. Local finiteness of surface area follows from
the growth bound, and compactness of the support on S from closedness of S. -/
theorem approximates_exists {U S : Set Space} {f : Test} {A : ℝ} (hS : IsClosed S)
    (hA : 0 ≤ A) (hG : Growth (surfaceMeasure S) A 0)
    (hb : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ x ∈ tsupport f ∩ S, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ y : Space, dist x y ≤ r ∧ Metric.closedBall y (c * r) ⊆ U) :
    ∃ g : ℕ → Test, Approximates U S f g := by
  obtain ⟨c, r₀, hc, hr₀, hb⟩ := hb
  have hK : IsCompact (tsupport f ∩ S) := f.hasCompactSupport.isCompact.inter_right hS
  have hz : ∀ᵐ x ∂surfaceMeasure S, x ∉ tsupport f ∩ S → f x = 0 := by
    filter_upwards [(ae_restrict_mem hS.measurableSet : ∀ᵐ x ∂surfaceMeasure S, x ∈ S)] with x hx h
    exact image_eq_zero_of_notMem_tsupport fun h1 => h ⟨h1, hx⟩
  rcases (tsupport f ∩ S).eq_empty_or_nonempty with he | hne
  · have h0 : tsupport ((0 : Test) : Space → ℝ) = ∅ := by simp
    refine ⟨fun _ => 0, fun _ => ?_, fun W _ _ => Eventually.of_forall fun _ => ?_,
      ⟨∅, isCompact_empty, fun _ => ?_⟩, ⟨0, fun _ x r _ => by simp⟩, fun ψ _ => ?_⟩
    · change tsupport ((0 : Test) : Space → ℝ) ⊆ U
      rw [h0]; exact empty_subset _
    · rw [h0]; exact empty_subset _
    · change tsupport ((0 : Test) : Space → ℝ) ⊆ ∅
      rw [h0]
    · have h1 : ∫ x, ψ x * f x ∂surfaceMeasure S = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with x hx
        simp [hx (by simp [he])]
      rw [h1]
      simp
  obtain ⟨M, hfM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  let r : ℕ → ℝ := fun n => r₀ / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hrle : ∀ n, r n ≤ r₀ := fun n =>
    div_le_self hr₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hrt : Tendsto r atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
    simpa [r, div_eq_mul_inv] using h1
  have hsmall : ∀ d : ℝ, 0 < d → ∀ B : ℝ, ∀ᶠ n in atTop, B * r n < d := fun d hd B => by
    have h1 := hrt.const_mul B
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hd
  choose g h1 h2 h3 h4 using fun n => one_scale hG hA hM hc (hr n) hK hne f.continuous hfM hz
    (fun x hx => hb x hx (r n) (hr n) (hrle n))
  refine ⟨g, h1, ?_, ⟨Metric.cthickening ((1 + c) * r₀) (tsupport f ∩ S), hK.cthickening, ?_⟩,
    ⟨M * A * (3 + c) ^ 2 * (1 + 8 / c ^ 3), h3⟩, ?_⟩
  · intro W hW hKW
    obtain ⟨d, hd, hdW⟩ := hK.exists_cthickening_subset_open hW hKW
    filter_upwards [hsmall d hd (1 + c)] with n hn
    exact ((h2 n).trans (Metric.cthickening_mono hn.le _)).trans hdW
  · intro n
    exact (h2 n).trans (Metric.cthickening_mono
      (mul_le_mul_of_nonneg_left (hrle n) (by positivity)) _)
  · intro ψ hψ
    set I : ℝ := ∫ x in tsupport f ∩ S, |f x| ∂surfaceMeasure S
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    rw [Metric.tendsto_atTop']
    intro ε hε
    have hω : 0 < ε / (I + 1) := by positivity
    have hu := hK.uniformContinuousAt_of_continuousAt ψ (fun x _ => hψ.continuousAt)
      (Metric.dist_mem_uniformity hω)
    obtain ⟨d, hd, hdu⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hsmall d hd (2 + c))
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine (h4 n ψ hψ (ε / (I + 1)) fun x hx y hy => ?_).trans_lt ?_
    · have h5 : dist x y < d := by
        rw [dist_comm]
        exact hy.trans_lt (hn₀ n hn.le)
      have h6 : dist (ψ x) (ψ y) < ε / (I + 1) := hdu h5 hx
      rw [dist_comm, Real.dist_eq] at h6
      exact h6.le
    · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith

end QuarticField.SmoothSide
end
