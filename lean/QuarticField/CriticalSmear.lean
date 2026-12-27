-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inner
public import QuarticField.Atomic
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField
open Critical PeriodicMass Threshold

namespace CriticalSmear

/-- The periodic field at the adjusted critical mass, before either limit. -/
abbrev state (p : Parameters) (n s : ℕ) : State :=
  torusState {p with mass := Inputs.adjusted p n, field := 0} n s

theorem sitePair_eq_critLaw (p : Parameters) (n s : ℕ) (i j : Site) :
    sitePair p n s i j = ∫ φ, φ (wrap n s i) * φ (wrap n s j) ∂critLaw p n s := by
  rw [sitePair, Critical.periodic_eq]

def mass (n : ℕ) (f : Test) : ℝ := mesh n ^ 3 * ∑' i : Site, f (point n i)

def MassBounds (n : ℕ) (f : Test) : Prop := 1/2 ≤ mass n f ∧ mass n f ≤ 2

end CriticalSmear

namespace CriticalSmear
open LatticeGibbs.Quartic
variable {p : Parameters} {n s : ℕ} {f g : Test} {z : Space}

theorem unit_translate (z : Space) (hg : UnitSmear g) : UnitSmear (translateTest z g) := by
  refine ⟨fun x => hg.1 (x + -z), ?_⟩
  change (∫ x, g (x + -z)) = 1
  rw [integral_add_right_eq_self, hg.2]

private def samples (n : ℕ) (f : Test) (S : Finset Site) : Prop :=
  ∀ i, i ∈ S ↔ f (point n i) ≠ 0

private theorem finite_samples (n : ℕ) (f : Test) : ∃ S, samples n f S := by
  obtain ⟨S,hS⟩ := Evaluation.sites_finite n (show IsCompact (tsupport f) from f.hasCompactSupport)
  refine ⟨S.filter fun i => f (point n i) ≠ 0,fun i => ?_⟩
  rw [Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨hS i (subset_tsupport f h),h⟩⟩

private def weight (n : ℕ) (f : Test) (i : Site) := mesh n ^ 3 * f (point n i)

variable {S T : Finset Site}

private theorem mass_sum (hS : samples n f S) : mass n f = ∑ i ∈ S, weight n f i := by
  rw [mass, tsum_eq_sum (s := S) (fun i hi => not_ne_iff.mp (mt (hS i).mpr hi)), Finset.mul_sum]
  rfl

private theorem field_sum (hS : samples n f S) (φ : Torus n s → ℝ) :
    torusField n s φ f = ∑ i ∈ S, weight n f i * φ (wrap n s i) := by
  rw [torusField, tsum_eq_sum (s := S) (fun i hi => by
    rw [not_ne_iff.mp (mt (hS i).mpr hi),zero_mul]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem pair_integral (p : Parameters) (n s : ℕ) (f g : Test) (z : Space) :
    pair (state p n s) f g z =
      ∫ φ, torusField n s φ f * torusField n s φ (translateTest z g)
        ∂(torus p s n (Inputs.adjusted p n)).toMeasure := by
  have hm : Measurable (fun X : Field => X f * X (translateTest z g)) := by fun_prop
  rw [pair, state, torusState, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField n s).aemeasurable hm.aestronglyMeasurable]
  rfl

private theorem expand_pair (p : Parameters) (s : ℕ) (hS : samples n f S)
    (hT : samples n (translateTest z g) T) :
    Integrable (fun X => X f * X (translateTest z g)) (state p n s).toMeasure ∧
    pair (state p n s) f g z =
      ∑ i ∈ S, ∑ j ∈ T, (weight n f i * weight n (translateTest z g) j) * sitePair p n s i j := by
  let μ := (torus p s n (Inputs.adjusted p n)).toMeasure
  let w := fun i j => weight n f i * weight n (translateTest z g) j
  have hi (i j : Site) : Integrable (fun φ => φ (wrap n s i) * φ (wrap n s j)) μ :=
    integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) _ _
  have hij (i j : Site) (_ : j ∈ T) := (hi i j).const_mul (w i j)
  have hrow (i : Site) (_ : i ∈ S) :
      Integrable (fun φ => ∑ j ∈ T, w i j * (φ (wrap n s i) * φ (wrap n s j))) μ :=
    integrable_finsetSum _ (hij i)
  have he : (fun φ => torusField n s φ f * torusField n s φ (translateTest z g)) =
      fun φ => ∑ i ∈ S, ∑ j ∈ T, w i j * (φ (wrap n s i) * φ (wrap n s j)) := by
    funext φ
    rw [field_sum hS, field_sum hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  constructor
  · have hm : Measurable (fun X : Field => X f * X (translateTest z g)) := by fun_prop
    rw [state, torusState, ProbabilityMeasure.toMeasure_map, integrable_map_measure
      hm.aestronglyMeasurable (measurable_torusField n s).aemeasurable]
    change Integrable (fun φ => torusField n s φ f * torusField n s φ (translateTest z g)) μ
    rw [he]
    exact integrable_finsetSum _ hrow
  · rw [pair_integral, he, integral_finsetSum _ hrow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (hij i)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem pair_integrable (p : Parameters) (n s : ℕ) (f g : Test) (z : Space) :
    Integrable (fun X => X f * X (translateTest z g)) (state p n s).toMeasure := by
  obtain ⟨S,hS⟩ := finite_samples n f
  obtain ⟨T,hT⟩ := finite_samples n (translateTest z g)
  exact (expand_pair p s hS hT).1

private theorem weight_nonneg (n : ℕ) (hf : UnitSmear f) (i : Site) :
    0 ≤ weight n f i :=
  mul_nonneg (pow_pos (mesh_pos n) _).le (hf.1 _)

/-- A separate all-distance statement. It uses only zero-field positivity. -/
theorem pair_nonneg (spin : Inputs.PairInequalities) (p : Parameters) (n s : ℕ)
    (hf : UnitSmear f) (hg : UnitSmear g) (z : Space) :
    0 ≤ pair (state p n s) f g z := by
  obtain ⟨S,hS⟩ := finite_samples n f
  obtain ⟨T,hT⟩ := finite_samples n (translateTest z g)
  rw [(expand_pair p s hS hT).2]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (weight_nonneg n hf i) (weight_nonneg n (unit_translate z hg) j)) ?_
  rw [sitePair_eq_critLaw]
  exact spin.positive _ _ _ _ (Cut.bonds_symm n) (Cut.bonds_nonneg n)
    (mul_pos p.positive (pow_pos (mesh_pos n) 3)) _ _

/-- Integrating a uniform pointwise interval multiplies both endpoints
by the product of the two sampled masses, even if the lower bound is negative. -/
theorem sandwich {a b : ℝ} (hf : UnitSmear f) (hg : UnitSmear g)
    (h : ∀ i j : Site, f (point n i) ≠ 0 → translateTest z g (point n j) ≠ 0 →
      a ≤ sitePair p n s i j ∧ sitePair p n s i j ≤ b) :
    mass n f * mass n (translateTest z g) * a ≤ pair (state p n s) f g z ∧
    pair (state p n s) f g z ≤ mass n f * mass n (translateTest z g) * b := by
  obtain ⟨S,hS⟩ := finite_samples n f
  obtain ⟨T,hT⟩ := finite_samples n (translateTest z g)
  have total (t : ℝ) :
      mass n f * mass n (translateTest z g) * t =
        ∑ i ∈ S, ∑ j ∈ T, (weight n f i * weight n (translateTest z g) j) * t := by
    rw [mass_sum hS, mass_sum hT, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hw (i j) := mul_nonneg (weight_nonneg n hf i) (weight_nonneg n (unit_translate z hg) j)
  rw [total, total, (expand_pair p s hS hT).2]
  constructor
  · exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (h i j ((hS i).mp hi) ((hT j).mp hj)).1 (hw i j)
  · exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (h i j ((hS i).mp hi) ((hT j).mp hj)).2 (hw i j)

private theorem separation {x y : Space} (hx : ‖x‖ ≤ ‖z‖ / 4) (hy : ‖y - z‖ ≤ ‖z‖ / 4) :
    ‖z‖ / 2 ≤ dist x y ∧ dist x y ≤ 2 * ‖z‖ := by
  rw [← dist_eq_norm] at hy
  have h1 := dist_triangle z y x
  have h2 := dist_triangle z x 0
  have h3 := dist_triangle x 0 z
  have h4 := dist_triangle x z y
  simp only [dist_zero_right, dist_zero_left, dist_comm z y, dist_comm y x] at h1 h2 h3 h4
  constructor <;> linarith only [hx, hy, h1, h2, h3, h4, norm_nonneg z]

variable {c C : ℝ}

private theorem compare_powers {r R : ℝ} (hc : 0 < c) (hC : 0 < C) (hR : 0 < R)
    (hr : R/2 ≤ r) (hr' : r ≤ 2*R) :
    (c/4) / (R * Real.sqrt R) ≤ c / (r * Real.sqrt r) ∧ C / r ≤ (2*C) / R := by
  have hr0 := (half_pos hR).trans_le hr
  have hs : Real.sqrt r ≤ 2 * Real.sqrt R := by
    calc
      _ ≤ Real.sqrt (2^2 * R) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hd := mul_le_mul hr' hs (Real.sqrt_nonneg r) (by positivity)
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hc.le (by positivity) hd)
    ring
  · exact (div_le_div_of_nonneg_left hC.le (half_pos hR) hr).trans_eq (by ring)

private theorem on_support (hc : 0 < c) (hC : 0 < C) (hpair : SiteBounds p c C n s)
    (hz : 2 ≤ ‖z‖) (hL : 20 * ‖z‖ ≤ (side s : ℝ)) {i j : Site}
    (hi : ‖point n i‖ ≤ ‖z‖ / 4) (hj : ‖point n j - z‖ ≤ ‖z‖ / 4) :
    (c/4) / (‖z‖ * Real.sqrt ‖z‖) - C / side s ≤ sitePair p n s i j ∧
    sitePair p n s i j ≤ (2*C) / ‖z‖ + C / side s := by
  obtain ⟨hr,hr'⟩ := separation hi hj
  obtain ⟨hlo,hhi⟩ := hpair i j (by linarith only [hr,hz]) (by linarith only [hr',hL])
  obtain ⟨hl,hu⟩ := compare_powers hc hC (by linarith only [hz]) hr hr'
  exact ⟨by linarith only [hl,hlo], by linarith only [hu,hhi]⟩

private theorem normalize {m R L v : ℝ} (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) (hL : 0 < L)
    (hm : 1/4 ≤ m) (hm' : m ≤ 4)
    (ha : m * ((c/4) / (R * Real.sqrt R) - C / L) ≤ v)
    (hb : v ≤ m * ((2*C) / R + C / L)) :
    (c/16) / (R * Real.sqrt R) - (4*C) / L ≤ v ∧ v ≤ (8*C) / R + (4*C) / L := by
  constructor
  · refine le_trans ?_ ha
    rw [mul_sub]
    calc
      _ = (1/4) * ((c/4) / (R * Real.sqrt R)) - 4 * (C / L) := by ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul_of_nonneg_right hm' (by positivity))
  · refine (hb.trans (mul_le_mul_of_nonneg_right hm' (by positivity))).trans_eq ?_
    ring

/-- Finite-side estimate with the two original support sets. The error
term uses the upper mass bound independently of the sign of the lower endpoint. -/
theorem bounds (hc : 0 < c) (hC : 0 < C) (hpair : SiteBounds p c C n s)
    (hf : UnitSmear f) (hg : UnitSmear g)
    (hz : 2 ≤ ‖z‖) (hL : 20 * ‖z‖ ≤ (side s : ℝ))
    (hfs : tsupport f ⊆ Metric.closedBall 0 (‖z‖ / 4))
    (hgs : tsupport g ⊆ Metric.closedBall 0 (‖z‖ / 4))
    (hF : MassBounds n f) (hG : MassBounds n (translateTest z g)) :
    (c/16) / (‖z‖ * Real.sqrt ‖z‖) - (4*C) / side s ≤ pair (state p n s) f g z ∧
    pair (state p n s) f g z ≤ (8*C) / ‖z‖ + (4*C) / side s := by
  have h0 : 0 ≤ mass n f := (by norm_num : (0:ℝ) ≤ 1/2).trans hF.1
  have h1 : 0 ≤ mass n (translateTest z g) := (by norm_num : (0:ℝ) ≤ 1/2).trans hG.1
  have hm : 1/4 ≤ mass n f * mass n (translateTest z g) :=
    (by norm_num : (1:ℝ)/4 ≤ 1/2 * (1/2)).trans (mul_le_mul hF.1 hG.1 (by norm_num) h0)
  have hm' : mass n f * mass n (translateTest z g) ≤ 4 :=
    (mul_le_mul hF.2 hG.2 h1 (by norm_num)).trans (by norm_num)
  have h : ∀ i j : Site, f (point n i) ≠ 0 → translateTest z g (point n j) ≠ 0 →
      (c/4) / (‖z‖ * Real.sqrt ‖z‖) - C / side s ≤ sitePair p n s i j ∧
      sitePair p n s i j ≤ (2*C) / ‖z‖ + C / side s := by
    intro i j hi hj
    apply on_support hc hC hpair hz hL
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hfs (subset_tsupport f hi)
    · change g (point n j - z) ≠ 0 at hj
      simpa only [Metric.mem_closedBall, dist_zero_right] using hgs (subset_tsupport g hj)
  obtain ⟨ha,hb⟩ := sandwich hf hg h
  exact normalize hc hC (by linarith only [hz]) (by unfold side; positivity) hm hm' ha hb

theorem support_radius (f g : Test) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Space, R ≤ ‖z‖ → 2 ≤ ‖z‖ ∧
      tsupport f ⊆ Metric.closedBall 0 (‖z‖ / 4) ∧ tsupport g ⊆ Metric.closedBall 0 (‖z‖ / 4) := by
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport f) from f.hasCompactSupport).isBounded.subset_closedBall 0
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport g) from g.hasCompactSupport).isBounded.subset_closedBall 0
  refine ⟨max 2 (max (4*a) (4*b)), by positivity, fun z hz => ?_⟩
  rw [max_le_iff, max_le_iff] at hz
  exact ⟨hz.1,ha.trans (Metric.closedBall_subset_closedBall (by linarith only [hz.2.1])),
    hb.trans (Metric.closedBall_subset_closedBall (by linarith only [hz.2.2]))⟩

theorem massBounds_of_tendsto (hf : UnitSmear f)
    (h : Tendsto (fun n => mesh n ^ 3 * ∑' i : Site, f (point n i)) atTop (𝓝 (∫ x, f x))) :
    ∀ᶠ n in atTop, MassBounds n f := by
  rw [hf.2] at h
  exact h.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))

/-- The side tends to infinity through the reference powers of two.
For each fixed side, the mesh threshold may also depend on the translation. -/
def LatticePower (p : Parameters) (f g : Test) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 0 < R ∧ ∀ z : Space, R ≤ ‖z‖ →
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      c / (‖z‖ * Real.sqrt ‖z‖) - C / side (refIndex j) ≤ pair (state p n (refIndex j)) f g z ∧
      pair (state p n (refIndex j)) f g z ≤ C / ‖z‖ + C / side (refIndex j)

theorem power_bounds (hzhao : Inputs.ZhaoCriticalPairs p)
    (hmass : ∀ h : Test, UnitSmear h → ∀ᶠ n in atTop, MassBounds n h)
    (hf : UnitSmear f) (hg : UnitSmear g) : LatticePower p f g := by
  obtain ⟨c,C,hc,hC,hside⟩ := hzhao
  obtain ⟨R,hR,hfit⟩ := support_radius f g
  refine ⟨c/16,8*C,R,by positivity,by positivity,hR,fun z hz => ?_⟩
  obtain ⟨hz',hfs,hgs⟩ := hfit z hz
  filter_upwards [hside,ref_tendsto.eventually (eventually_ge_atTop (20 * ‖z‖))] with j hj hL
  filter_upwards [hj,hmass f hf,hmass (translateTest z g) (unit_translate z hg)] with n hn hF hG
  obtain ⟨hl,hu⟩ := bounds hc hC hn hf hg hz' hL hfs hgs hF hG
  have he : (4*C) / side (refIndex j) ≤ (8*C) / side (refIndex j) :=
    div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)
  exact ⟨(sub_le_sub le_rfl he).trans hl,hu.trans (add_le_add le_rfl he)⟩

end CriticalSmear
end QuarticField
end
