-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutResample

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace RealRadius

/-- The free sites of the open physical cube of real radius R.
The norm on Space is the maximum of the three coordinate norms. -/
def sites (n : ℕ) (R : ℝ) : Finset Site :=
  (Recenter.sites n (W := Metric.ball (0 : Space) R) Metric.isBounded_ball).choose

theorem mem_sites {n : ℕ} {R : ℝ} (x : Site) :
    x ∈ sites n R ↔ ‖point n x‖ < R := by
  rw [← dist_zero_right (point n x), ← Metric.mem_ball]
  exact (Recenter.sites n (W := Metric.ball (0 : Space) R) Metric.isBounded_ball).choose_spec x

theorem sites_nat (n : ℕ) {k : ℕ} (hk : 0 < k) : sites n k = cube n k := by
  ext x
  rw [mem_sites, mem_cube hk]

/-- Constant exterior pins at the two endpoints of the cut interval. -/
def pins (n : ℕ) (B : Finset Site) (b : Bool) : Pins B :=
  fun _ => if b then (mesh n)⁻¹ else -(mesh n)⁻¹

/-- Cut the pinned spin law before mapping to the usual box field. -/
def box (p : Parameters) (n : ℕ) (R : ℝ) (b : Bool) : State :=
  cutField p n (sites n R) (pins n (sites n R) b)

theorem box_nat {p : Parameters} {n k : ℕ} {b : Bool} {P : State}
    (hk : 0 < k) (h : CutBox p n k b P) : box p n k b = P := by
  rw [h.eq_cutField, box, sites_nat n hk]
  rfl

/-- The lower mesh limit at the negative pins in Proposition 8.1. -/
def minus (p : Parameters) (F : Field → ℝ) (R : ℝ) : ℝ :=
  liminf (fun n => expectation (box p n R false) F) atTop

/-- The upper mesh limit at the positive pins in Proposition 8.1. -/
def plus (p : Parameters) (F : Field → ℝ) (R : ℝ) : ℝ :=
  limsup (fun n => expectation (box p n R true) F) atTop

/-- A unit physical buffer includes every exterior neighbour at every mesh. -/
theorem room (n : ℕ) {r R : ℝ} (gap : r + 1 ≤ R) :
    Shifted.Room (sites n r) (sites n R) 0 := by
  have hm : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · intro i hi
    rw [add_zero, mem_sites]
    exact ((mem_sites i).mp hi).trans_le (by linarith only [gap])
  · intro j hj
    rw [add_zero, mem_sites]
    obtain ⟨i, hi, hij⟩ := TorusChart.exterior_neighbor hj
    have hs := (norm_sub_norm_le (point n j) (point n i)).trans (Recenter.step hij)
    linarith only [hs, hm, (mem_sites i).mp hi, gap]

variable {F : Field → ℝ}

/-- A single compact support works for the original observable at all meshes. -/
theorem local_cylinder (hf : IncreasingCylinder F) :
    ∃ t : ℝ, Measurable[regionSigma (Metric.closedBall (0 : Space) t)] F := by
  obtain ⟨k, r, M, d, rfl⟩ := OrderTests.represent hf
  let U := Metric.closedBall (0 : Space) (r : ℝ)
  let f (i : Fin k) : ↥(regionTests U) := ⟨d.f i, d.supported i⟩
  have hm : Measurable[regionSigma U] (observe U) := Measurable.of_comap_le le_rfl
  have hg : Measurable (fun y : Inside U => d.g (fun i => y (f i))) :=
    d.g.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (f i))
  exact ⟨r, hg.comp hm⟩

private theorem cut_expectation (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B)
    (hf : IncreasingCylinder F) :
    expectation (cutField p n B η) F =
      ∫ φ, F (boxField n B φ) ∂(cutPinned p n B η).toMeasure := by
  rw [expectation, cutField, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable (PinOrder.meas hf).aestronglyMeasurable]

/-- Condition a larger cut box on the exterior neighbours of B. Its expectation
of the same local cylinder lies between the two extreme cut expectations on B. -/
theorem cut_sandwich (p : Parameters) {n : ℕ} {B D : Finset Site}
    (fit : Shifted.Room B D 0) (η : Pins D) {U : Set Space}
    (inside : ∀ x, point n x ∈ U → x ∈ B)
    (hf : IncreasingCylinder F) (hloc : Measurable[regionSigma U] F) :
    expectation (cutField p n B (pins n B false)) F ≤ expectation (cutField p n D η) F ∧
    expectation (cutField p n D η) F ≤ expectation (cutField p n B (pins n B true)) F := by
  obtain ⟨M, _, hM⟩ := hf.bound
  let G := F ∘ boxField n B
  let μ := (cutPinned p n D η).toMeasure
  let V (φ : ↥D → ℝ) := ∫ x, G x ∂(cutPinned p n B (BoxSampling.rawPins fit φ)).toMeasure
  have hg : Measurable G := (PinOrder.meas hf).comp (measurable_boxField _ _)
  have bg (x) : |G x| ≤ M := hM _
  have eq : expectation (cutField p n D η) F = ∫ φ, V φ ∂μ := by
    rw [cut_expectation p n D η hf]
    simp_rw [BoxSampling.read_local p fit inside hloc]
    exact BoxSampling.replace_pinned fit true p n η hg bg
  have hv : Measurable V :=
    (BoxSampling.mean_measurable true p n B hg).comp (BoxSampling.raw_measurable fit)
  have hi : Integrable V μ :=
    BoxSampling.bounded_int μ hv (M := M) (fun _ => BoxSampling.bound _ bg)
  let E (b : Bool) := expectation (cutField p n B (pins n B b)) F
  have bounds : ∀ᵐ φ ∂μ, E false ≤ V φ ∧ V φ ≤ E true := by
    filter_upwards [BoundaryCost.cut_support p n D η] with φ hφ
    have ha : admissible n (BoxSampling.rawPins fit φ) :=
      fun j => hφ (Shifted.layer fit j).val
    have hlo : pins n B false ≤ BoxSampling.rawPins fit φ := fun j => (abs_le.mp (ha j)).1
    have hhi : BoxSampling.rawPins fit φ ≤ pins n B true := fun j => (abs_le.mp (ha j)).2
    have he : V φ = expectation (cutField p n B (BoxSampling.rawPins fit φ)) F :=
      (cut_expectation p n B _ hf).symm
    rw [he]
    exact ⟨Below.iff_expectation.mp (PinOrder.field_order p n B hlo) F hf,
      Below.iff_expectation.mp (PinOrder.field_order p n B hhi) F hf⟩
  rw [eq]
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const (E false)) hi (bounds.mono fun _ h => h.1)
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hi (integrable_const (E true)) (bounds.mono fun _ h => h.2)

/-- The cut comparison persists under mesh refinement. Boundedness of the
cylinder supplies both sides of the real liminf and limsup inequalities. -/
theorem mesh_order (p : Parameters) (hf : IncreasingCylinder F) {t r R : ℝ}
    (hloc : Measurable[regionSigma (Metric.closedBall (0 : Space) t)] F)
    (ht : t < r) (gap : r + 1 ≤ R) :
    minus p F r ≤ minus p F R ∧ plus p F R ≤ plus p F r := by
  have inside (n : ℕ) (x : Site) (hx : point n x ∈ Metric.closedBall (0 : Space) t) :
      x ∈ sites n r := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (mem_sites x).mpr (hx.trans_lt ht)
  have cmp (n : ℕ) (b : Bool) :=
    cut_sandwich p (room n gap) (pins n (sites n R) b) (inside n) hf hloc
  obtain ⟨M, _, hM⟩ := hf.bound
  have bound (s : ℝ) (b : Bool) : ∀ᶠ n in atTop,
      -M ≤ expectation (box p n s b) F ∧ expectation (box p n s b) F ≤ M :=
    Eventually.of_forall fun n => abs_le.mp (BoxSampling.bound (box p n s b).toMeasure hM)
  have lower (s : ℝ) (b : Bool) :=
    isBoundedUnder_of_eventually_ge ((bound s b).mono fun _ h => h.1)
  have upper (s : ℝ) (b : Bool) :=
    isBoundedUnder_of_eventually_le ((bound s b).mono fun _ h => h.2)
  constructor
  · exact liminf_le_liminf (Eventually.of_forall fun n => (cmp n false).1)
      (lower r false) (upper R false).isCoboundedUnder_ge
  · exact limsup_le_limsup (Eventually.of_forall fun n => (cmp n true).2)
      (lower R true).isCoboundedUnder_le (upper r true)

variable {p : Parameters} {lo hi : State}

/-- Recover the two integer limits for these particular cut laws, regardless
of the witnesses chosen by ExtremalApprox. -/
theorem integer_limits (h : ExtremalApprox p lo hi) (hf : IncreasingCylinder F) :
    Tendsto (fun k : ℕ => minus p F k) atTop (𝓝 (expectation lo F)) ∧
    Tendsto (fun k : ℕ => plus p F k) atTop (𝓝 (expectation hi F)) := by
  obtain ⟨C, hC, _, hlim⟩ := h
  have eq (k : ℕ) (hk : 0 < k) (n : ℕ) (b : Bool) := box_nat hk (hC n k b)
  constructor
  · refine (hlim F hf).1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [minus, eq k hk]
  · refine (hlim F hf).2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [plus, eq k hk]

end RealRadius

/-- Proposition 8.1 for arbitrary real physical radii tending to infinity.
Only the comparison cubes use integer radii. Both mesh limits use the cut
law on the exact open cube and the original observable F. -/
theorem ExtremalApprox.real_radius {p : Parameters} {lo hi : State}
    (h : ExtremalApprox p lo hi) {F : Field → ℝ} (hf : IncreasingCylinder F) :
    Tendsto (RealRadius.minus p F) atTop (𝓝 (expectation lo F)) ∧
    Tendsto (RealRadius.plus p F) atTop (𝓝 (expectation hi F)) := by
  obtain ⟨t, hloc⟩ := RealRadius.local_cylinder hf
  obtain ⟨hm, hp⟩ := RealRadius.integer_limits h hf
  let inner (R : ℝ) := ⌊R⌋₊ - 1
  let outer (R : ℝ) := ⌈R⌉₊ + 1
  have hin : Tendsto inner atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (k + 1))]
      with R hR
    change k + 1 ≤ ⌊R⌋₊ at hR
    exact Nat.le_sub_one_of_lt hR
  have hout : Tendsto outer atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_succ ⌈R⌉₊) tendsto_nat_ceil_atTop
  have hsmall : ∀ᶠ R in atTop,
      RealRadius.minus p F (inner R) ≤ RealRadius.minus p F R ∧
      RealRadius.plus p F R ≤ RealRadius.plus p F (inner R) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_natCast_atTop_atTop.comp hin).eventually (eventually_gt_atTop t)] with R hR ht
    refine RealRadius.mesh_order p hf hloc ht ?_
    have hk : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
    change ((⌊R⌋₊ - 1 : ℕ) : ℝ) + 1 ≤ R
    rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
    exact Nat.floor_le (zero_le_one.trans hR)
  have hlarge : ∀ᶠ R in atTop,
      RealRadius.minus p F R ≤ RealRadius.minus p F (outer R) ∧
      RealRadius.plus p F (outer R) ≤ RealRadius.plus p F R := by
    filter_upwards [eventually_gt_atTop t] with R ht
    refine RealRadius.mesh_order p hf hloc ht ?_
    change R + 1 ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.le_ceil R) 1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm.comp hin) (hm.comp hout)
      (hsmall.mono fun _ hR => hR.1) (hlarge.mono fun _ hR => hR.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hp.comp hout) (hp.comp hin)
      (hlarge.mono fun _ hR => hR.2) (hsmall.mono fun _ hR => hR.2)⟩

end QuarticField
end
