-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PatchTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace CommonTrace
open Infrared RecoverSpin
variable {s k n : ℕ} {p : Parameters} {K W : Set Space}

theorem one_site (x : Site) (φ : Torus n s → ℝ) :
    torusField n s φ (spinTest n x) / mesh n^3 = φ (Critical.wrap n s x) := by
  unfold torusField
  rw [tsum_eq_single x (fun y hy => by rw [spinTest_point, ite_eq_right hy, zero_mul]),
    spinTest_point, ite_eq_left rfl, one_mul, mul_div_cancel_left₀ _ (pow_pos (mesh_pos n) 3).ne']
  rfl

theorem one_site_box {B : Finset Site} (x : ↥B) (φ : ↥B → ℝ) :
    boxField n B φ (spinTest n x.val) / mesh n^3 = φ x := by
  unfold boxField
  rw [Finset.sum_eq_single x,spinTest_point,ite_eq_left rfl,one_mul,
    mul_div_cancel_left₀ _ (pow_pos (mesh_pos n) 3).ne']
  · intro i _ hi
    rw [spinTest_point,ite_eq_right (fun he => hi (Subtype.ext he)), zero_mul]
  · simp

theorem inside (hk : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∀ᶠ n in atTop, ∀ x, point n x ∈ K → spinTest n x ∈ regionTests W := by
  obtain ⟨δ,hδ,h⟩ := hk.exists_thickening_subset_open ho hs
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx y hy
  change y ∈ tsupport (spinBump n x : Space → ℝ) at hy
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall] at hy
  change dist y (point n x) ≤ mesh n / 2 at hy
  exact h (Metric.mem_thickening_iff.mpr ⟨_,hx,hy.trans_lt (by linarith only [hn,hδ])⟩)

def localSmear (W : Set Space) (n : ℕ) (x : Torus n s → Site)
    (a : Torus n s → ℝ) (u : Inside W) :=
  ∑ i, a i * (reading W (spinTest n (x i)) u / mesh n ^ 3)

theorem local_meas (W : Set Space) (n : ℕ) (x : Torus n s → Site) (a : Torus n s → ℝ) :
    Measurable (localSmear W n x a) :=
  Finset.measurable_sum _ (fun _ _ => ((measurable_reading _ _).div_const _).const_mul _)

theorem local_error {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {Q : State} (hq : Reference (FieldTilt.zero p) s Q)
    (ho : IsOpen W) (hs : K ⊆ W)
    (x : ∀ n, Torus n s → Site) (hx : ∀ n i, Critical.wrap n s (x n i) = i)
    {a : ∀ n, Torus n s → ℝ} {f : ℕ → Test}
    (ha : ∀ᶠ n in atTop, ∀ i, a n i ≠ 0 → point n (x n i) ∈ K)
    (h : Smooths data a f)
    (d : ℝ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real {X | d <
        |localSmear W n (x n) (a n) (observe W X) - X (f r)|} ≤ ε := by
  let Z := fun n (X : Field) => ∑ i, a n i * (X (spinTest n (x n i)) / mesh n ^ 3)
  have hm (n) : Measurable (Z n) := by unfold Z; fun_prop
  have hz (n) (φ : Torus n s → ℝ) : Z n (torusField n s φ) = smear (a n) φ := by
    simp only [Z,one_site,hx,smear]
  filter_upwards [tilted_probability hk dom spin bump hq h Z hm hz d hd ε he] with r hr
  filter_upwards [hr,ha,inside hk ho hs] with n hn hsup hs'
  have heq (X : Field) : localSmear W n (x n) (a n) (observe W X) = Z n X := by
    unfold Z localSmear
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : a n i = 0
    · simp [h0]
    rw [reading_observe (hs' _ (hsup _ h0))]
  simp_rw [heq]
  exact hn

/-- Joint convergence for finite lists of local lattice smears on
a sequence of mixtures. Their weights may be signed. -/
theorem joint_box {data : Sampling s K} (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (pair : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {T : State} (ht : Reference (FieldTilt.zero p) s T)
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (ho : IsOpen W) (hs : K ⊆ W) (hw : Encloses W s)
    {n : ℕ → ℕ} {D : ℕ → Finset Site} {P : ℕ → State} {Q : State}
    (hn : Exhausts n D) (hp : ∀ j, Mixture p (n j) (D j) (P j)) (hq : LocalWeak P Q)
    (x : ∀ n, Torus n s → Site) (hx : ∀ n i, Critical.wrap n s (x n i) = i)
    (a : Fin k → ∀ n, Torus n s → ℝ) (f : Fin k → ℕ → Test)
    (ha : ∀ i, ∀ᶠ n in atTop, ∀ j, a i n j ≠ 0 → point n (x n j) ∈ K)
    (h : ∀ i, Smooths data (a i) (f i))
    (Y : Field → Fin k → ℝ) (hy : Measurable Y)
    (hl : ∀ i, TendstoInMeasure Q.toMeasure (fun r X => X (f i r)) atTop (fun X => Y X i))
    {F : Field → ℝ} (hf : ContinuousObservable F) {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun j => ∫ X, F X * g (fun i =>
      localSmear W (n j) (x (n j)) (a i (n j)) (observe W X)) ∂(P j).toMeasure)
        atTop (𝓝 (∫ X, F X * g (Y X) ∂Q.toMeasure)) := by
  let Z := fun n u i => localSmear W n (x n) (a i n) u
  have hm (n) : Measurable (Z n) := Measurable.of_eval fun _ => local_meas _ _ _ _
  exact JointTrace.product hq (on_boxes spin fixed hw hn hp Z hm Y hy (fun r i => f i r)
    (fun i => (h i).1.mono fun _ hu => hu.trans hs)
    (fun i => local_error hk dom pair bump ht ho hs x hx (ha i) (h i)) hl) hf hg hM

end CommonTrace

end QuarticField
end
