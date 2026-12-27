-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutMixture

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField
namespace BoxSampling

variable {p : Parameters} {n R : ℕ} {B D : Finset Site} {cut : Bool}

/-- The cost of checking a set of spins depends on its own size, even
when the surrounding box has no upper size bound. -/
def Rare (p : Parameters) (n : ℕ) : Prop :=
  ∀ (D : Finset Site) (η : Pins D), admissible n η →
    ∀ S : Finset (↥D), (S.card : ℝ) ≤ (4 / (mesh n) ^ 2) ^ 3 →
      (pinned p n D η).toMeasure.real (Cut.admitted (mesh n) S)ᶜ ≤ mesh n

private theorem exp_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, 2 * (4 / (mesh n) ^ 2) ^ 3 *
      Real.exp (-c / Real.sqrt (mesh n)) ≤ mesh n := by
  have ht : Tendsto (fun n => Real.sqrt (mesh n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using Cut.mesh_small.sqrt,
      Eventually.of_forall fun n => Real.sqrt_pos.mpr (mesh_pos n)⟩
  have hu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (14 : ℕ) c hc).comp
    ht.inv_tendsto_nhdsGT_zero
  have hv : Tendsto (fun n => 2 * (4 / (mesh n) ^ 2) ^ 3 *
      Real.exp (-c / Real.sqrt (mesh n)) / mesh n) atTop (𝓝 0) := by
    have h := hu.const_mul 128
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Pi.inv_apply, Real.rpow_natCast, div_eq_mul_inv]
    rw [show (Real.sqrt (mesh n))⁻¹ ^ 14 = (mesh n)⁻¹ ^ 7 by
      rw [show (14 : ℕ) = 2 * 7 by decide, pow_mul, inv_pow, Real.sq_sqrt (mesh_pos n).le]]
    ring
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (div_le_one (mesh_pos n)).mp hn.le

theorem rare (p : Parameters) (spin : Inputs.SpinInequalities) :
    ∀ᶠ n in atTop, Rare p n := by
  obtain ⟨c, hc, he⟩ := Cut.pinned_cost p Free.green_bounds spin.finite
  filter_upwards [he, exp_small hc] with n hn hs
  intro D η hη S hS
  exact (((hn D η hη).2 S).2.1).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_pos _).le).trans hs)

theorem inner_size (hR : 0 < R) (hr : (R : ℝ) ≤ (mesh n)⁻¹) :
    ((cube n (R + 1)).card : ℝ) ≤ (4 / (mesh n) ^ 2) ^ 3 := by
  have ha := mesh_pos n
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [← one_div] at hr
  have h2 := (le_div_iff₀ ha).mp hr
  refine (cube_card_bound n (R + 1)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]

def shell (room : Shifted.Room B D 0) : Finset (↥D) :=
  Finset.univ.image fun j => (Shifted.layer room j).val

theorem shell_card (room : Shifted.Room (cube n R) D 0) :
    (shell room).card ≤ (cube n (R + 1)).card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_coe]
  refine Finset.card_le_card fun j hj => Shifted.cube_iff.mpr fun i => ?_
  have h := Shifted.face hj i
  have hp : 0 < (2 : ℤ) ^ (n + 1) := by positivity
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  omega

/-- The shell is always admissible in a cut box. For an uncut outer
box the same event fails with probability at most one mesh width. -/
theorem bad_shell (h : Rare p n) (hR : 0 < R) (hr : (R : ℝ) ≤ (mesh n)⁻¹)
    (room : Shifted.Room (cube n R) D 0) (cut : Bool)
    (ν : ProbabilityMeasure (Pins D)) (hν : ∀ᵐ η ∂ν.toMeasure, admissible n η) :
    (spinLaw cut p n D ν).toMeasure.real (Cut.admitted (mesh n) (shell room))ᶜ ≤ mesh n := by
  let A := (Cut.admitted (mesh n) (shell room))ᶜ
  have hm : MeasurableSet A := (Cut.measurable_admitted _ _).compl
  let G := A.indicator (fun _ => (1 : ℝ))
  have hg : Measurable G := measurable_const.indicator hm
  have hb (x) : |G x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [G, hx]
  have eq (μ : Measure (↥D → ℝ)) : μ.real A = ∫ x, G x ∂μ :=
    (integral_indicator_one hm).symm
  rw [eq, average cut p n D ν hg hb]
  have hi := bounded_int ν.toMeasure (mean_measurable cut p n D hg) (M := 1)
    (fun _ => bound _ hb)
  refine (integral_mono_ae hi (integrable_const (mesh n)) ?_).trans_eq (by simp)
  filter_upwards [hν] with η hη
  cases cut
  · rw [← eq]
    exact h D η hη (shell room)
      ((Nat.cast_le.mpr (shell_card room)).trans (inner_size hR hr))
  · have hz : G =ᵐ[(cutPinned p n D η).toMeasure] 0 := by
      filter_upwards [BoundaryCost.cut_support p n D η] with φ hφ
      have ha : φ ∈ Cut.admitted (mesh n) (shell room) := fun i _ => by
        rw [one_div]
        exact hφ i
      exact Set.indicator_of_notMem (show φ ∉ A from not_not.mpr ha) _
    change (∫ x, G x ∂(cutPinned p n D η).toMeasure) ≤ mesh n
    rw [integral_congr_ae hz]
    simpa using (mesh_pos n).le

def safePins (n : ℕ) (room : Shifted.Room B D 0) (φ : ↥D → ℝ) : Pins B :=
  if φ ∈ Cut.admitted (mesh n) (shell room) then rawPins room φ else 0

theorem safe_measurable (n : ℕ) (room : Shifted.Room B D 0) :
    Measurable (safePins n room) :=
  Measurable.ite (Cut.measurable_admitted _ _) (raw_measurable room) measurable_const

theorem safe_admissible (n : ℕ) (room : Shifted.Room B D 0) (φ : ↥D → ℝ) :
    admissible n (safePins n room φ) := by
  unfold safePins
  split_ifs with h
  · intro i
    rw [← one_div]
    exact h (Shifted.layer room i).val (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro i
    simp [inv_nonneg.mpr (mesh_pos n).le]

theorem safe_law (n : ℕ) (room : Shifted.Room B D 0) (μ : ProbabilityMeasure (↥D → ℝ)) :
    ∀ᵐ η ∂(μ.map (safePins n room)).toMeasure, admissible n η := by
  have hm : MeasurableSet {η : Pins B | admissible n η} := by
    unfold admissible
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _).abs measurable_const
  exact (ae_map_iff (safe_measurable n room).aemeasurable hm).mpr
    (ae_of_all _ (safe_admissible n room))

/-- Once the pins are admissible the two interior laws differ only by
conditioning on one event in the inner cube. -/
theorem inner_error (h : Rare p n) (hR : 0 < R) (hr : (R : ℝ) ≤ (mesh n)⁻¹)
    {η : Pins (cube n R)} (hη : admissible n η)
    {G : (↥(cube n R) → ℝ) → ℝ} (hg : Measurable G)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |G x| ≤ M) (b b' : Bool) :
    |(∫ x, G x ∂(law b p n (cube n R) η).toMeasure) -
      ∫ x, G x ∂(law b' p n (cube n R) η).toMeasure| ≤ 2 * M * mesh n := by
  have small : (pinned p n (cube n R) η).toMeasure.real (cutEvent n (cube n R))ᶜ ≤ mesh n := by
    rw [← admitted_eq]
    apply h _ η hη
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Nat.cast_le.mpr (Finset.card_le_card (Shifted.cube_mono (Nat.le_succ R)))).trans
      (inner_size hR hr)
  have e := (PinOrder.condition_error (pinned p n (cube n R) η).toMeasure
    (cutPinned p n (cube n R) η).toMeasure (cut_measurable _ _)
    (cutEvent_pos _ _ _ _) rfl G hg hb).trans (mul_le_mul_of_nonneg_left small (by positivity))
  have ha := mesh_pos n
  cases b <;> cases b'
  · rw [sub_self, abs_zero]; positivity
  · exact e
  · rw [abs_sub_comm]; exact e
  · rw [sub_self, abs_zero]; positivity

private theorem integrate_error {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (bf : ∀ x, |f x| ≤ M) (bg : ∀ x, |g x| ≤ M)
    {A : Set X} (hA : MeasurableSet A) (he : μ.real Aᶜ ≤ mesh n)
    (close : ∀ x ∈ A, |f x - g x| ≤ 2 * M * mesh n) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ 4 * M * mesh n := by
  have hi : Integrable (Aᶜ.indicator fun _ => 2 * M) μ := (integrable_const _).indicator hA.compl
  have hj := integrable_const (μ := μ) (2 * M * mesh n)
  rw [← integral_sub (bounded_int μ hf bf) (bounded_int μ hg bg), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.add hi) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Pi.add_apply, Real.norm_eq_abs]
    by_cases hx : x ∈ A
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), add_zero]
      exact close x hx
    rw [indicator_of_mem (mem_compl hx), two_mul M]
    exact (abs_sub _ _).trans (le_add_of_nonneg_of_le
      (mul_nonneg (add_nonneg hM hM) (mesh_pos n).le) (add_le_add (bf _) (bg _)))
  · rw [integral_add' hj hi, integral_indicator hA.compl, setIntegral_const,
      smul_eq_mul, integral_const, probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_right he hM]

/-- Choose the inner pin distribution once, independently of the local
test and of whether the replacement law has a cutoff. -/
theorem resample_bound (h : Rare p n) (hR : 0 < R) (hr : (R : ℝ) ≤ (mesh n)⁻¹)
    (room : Shifted.Room (cube n R) D 0) (b b' : Bool)
    (ν : ProbabilityMeasure (Pins D)) (hν : ∀ᵐ η ∂ν.toMeasure, admissible n η)
    {G : (↥(cube n R) → ℝ) → ℝ} (hg : Measurable G)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |G x| ≤ M) :
    let μ := spinLaw b p n D ν
    |(∫ φ, G (restrictSpins room φ) ∂μ.toMeasure) -
      ∫ x, G x ∂(spinLaw b' p n (cube n R) (μ.map (safePins n room))).toMeasure| ≤
        4 * M * mesh n := by
  dsimp only
  have hm := mean_measurable b' p n (cube n R) hg
  rw [replace room b p n ν hg hb, average b' p n (cube n R) _ hg hb,
    ProbabilityMeasure.toMeasure_map, integral_map (safe_measurable n room).aemeasurable
      hm.aestronglyMeasurable]
  refine integrate_error _ ((mean_measurable b p n _ hg).comp (raw_measurable room))
    (hm.comp (safe_measurable n room)) hM (fun _ => bound _ hb) (fun _ => bound _ hb)
    (Cut.measurable_admitted _ _) (bad_shell h hR hr room b ν hν) ?_
  intro φ hφ
  have eq : safePins n room φ = rawPins room φ := ite_eq_left hφ
  have ha := safe_admissible n room φ
  rw [eq] at ha
  simp only [Function.comp_apply, eq]
  exact inner_error h hR hr ha hg hM hb b b'

private theorem local_eq {U : Set Space} {F : Field → ℝ}
    (hloc : Measurable[regionSigma U] F) {X Y : Field}
    (h : observe U X = observe U Y) : F X = F Y := by
  obtain ⟨A, _, ha⟩ := hloc (measurableSet_singleton (F Y))
  have hy : observe U Y ∈ A := by
    change Y ∈ observe U ⁻¹' A
    rw [ha]
    exact rfl
  change X ∈ F ⁻¹' {F Y}
  rw [← ha, mem_preimage, h]
  exact hy

theorem read_local (p : Parameters) (room : Shifted.Room B D 0) {U : Set Space}
    (sites : ∀ x, point n x ∈ U → x ∈ B) {F : Field → ℝ}
    (hf : Measurable[regionSigma U] F) (φ : ↥D → ℝ) :
    F (boxField n D φ) = F (boxField n B (restrictSpins room φ)) := by
  apply local_eq hf
  have h := Recenter.box_read (p := p) (U := U) room (0 : Pins D)
    (n := n) (fun x hx => by simpa using sites x hx) φ
  rw [h]
  funext f
  simp only [Recenter.read, observe, boxField, add_zero]
  rfl

/-- A single law on the inner cube approximates every bounded local
observable, even if the outside cube grows arbitrarily fast. -/
theorem Mixed.inner {P : State} (hp : Mixed cut p n D P)
    (h : Rare p n) (hR : 0 < R) (hr : (R : ℝ) ≤ (mesh n)⁻¹)
    (room : Shifted.Room (cube n R) D 0) (b : Bool) :
    ∃ Q, Mixed b p n (cube n R) Q ∧ ∀ U : Set Space,
      (∀ x, point n x ∈ U → x ∈ cube n R) →
      ∀ F : Field → ℝ, Measurable[regionSigma U] F → ∀ M : ℝ, 0 ≤ M →
        (∀ X, |F X| ≤ M) → |expectation P F - expectation Q F| ≤ 4 * M * mesh n := by
  obtain ⟨ν, hν, rfl⟩ := hp.realize
  let μ := spinLaw cut p n D ν
  refine ⟨_, mixed_state b p n (cube n R) _ (safe_law n room μ), ?_⟩
  intro U hU F hloc M hM hb
  have hf : Measurable F := hloc.mono (regionSigma_le U) le_rfl
  rw [expectation, expectation, state, state, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, integral_map (measurable_boxField n D).aemeasurable
      hf.aestronglyMeasurable, integral_map (measurable_boxField n (cube n R)).aemeasurable
        hf.aestronglyMeasurable]
  simp_rw [read_local p room hU hloc]
  exact resample_bound h hR hr room cut b ν hν (G := F ∘ boxField n (cube n R))
    (hf.comp (measurable_boxField _ _)) hM (fun _ => hb _)

end BoxSampling
end QuarticField
end
