-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.JointTrace

variable {k : ℕ}

/-- Bounded measurable functions of the field and k real numbers, continuous along
local convergence of genuine distributions and convergence of the vector. -/
structure JointObservable (H : Field → (Fin k → ℝ) → ℝ) : Prop where
  measurable : Measurable (Function.uncurry H)
  bounded : ∃ C : ℝ, ∀ X z, |H X z| ≤ C
  continuous : ∀ (X : ℕ → Field) (Y : Field) (z : ℕ → Fin k → ℝ) (w : Fin k → ℝ),
    (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y → LocalConvergence X Y →
      Tendsto z atTop (𝓝 w) → Tendsto (fun n => H (X n) (z n)) atTop (𝓝 (H Y w))

/-- Evaluating the vector at fixed tests gives one of the observables in `LocalWeak`. -/
theorem JointObservable.test {H : Field → (Fin k → ℝ) → ℝ} (h : JointObservable H)
    (f : Fin k → Test) : ContinuousObservable (fun X => H X (fun i => X (f i))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hf : Measurable (fun X : Field => (X, fun i => X (f i))) :=
      measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (f i))
    exact h.measurable.comp hf
  · obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun X => hC X _⟩
  · intro X Y hx hy hl
    exact h.continuous X Y _ _ hx hy hl
      (tendsto_pi_nhds.mpr fun i => LocalConvergence.test hl hx hy (f i))

/-- The same smooth evaluations approximate Z on P and Y on T in probability.
For the discrete laws the limit in the mesh comes before the one in the smoothing index. -/
structure Approximated (P : ℕ → State) (T : State) (Z : ℕ → Field → Fin k → ℝ)
    (Y : Field → Fin k → ℝ) (f : ℕ → Fin k → Test) : Prop where
  discrete_measurable : ∀ n, AEMeasurable (Z n) (P n : Measure Field)
  limit_measurable : AEMeasurable Y (T : Measure Field)
  discrete : ∀ i, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
    (P n : Measure Field).real {X | δ < |Z n X i - X (f r i)|} ≤ ε
  limit : ∀ i, TendstoInMeasure (T : Measure Field) (fun r X => X (f r i)) atTop
    (fun X => Y X i)

/-- Two vectors close off an event of small probability have close expectations. -/
theorem close {μ : Measure Field} [IsProbabilityMeasure μ] {H : Field → (Fin k → ℝ) → ℝ}
    {U V : Field → Fin k → ℝ} {C δ ε : ℝ} (hm : Measurable (Function.uncurry H))
    (hb : ∀ X z, |H X z| ≤ C) (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hε : 0 ≤ ε)
    (hc : ∀ X z w, (∀ i, |z i - w i| ≤ δ) → |H X z - H X w| ≤ ε) :
    |(∫ X, H X (U X) ∂μ) - ∫ X, H X (V X) ∂μ| ≤
      ε + ∑ i, μ.real {X | δ < |U X i - V X i|} * (2 * C) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hi : ∀ W : Field → Fin k → ℝ, AEMeasurable W μ → Integrable (fun X => H X (W X)) μ := by
    intro W hW
    have hp : AEMeasurable (fun X => (X, W X)) μ := aemeasurable_id.prodMk hW
    exact Integrable.of_bound (hm.comp_aemeasurable hp).aestronglyMeasurable C
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hb X (W X))
  let A : Fin k → Set Field := fun i => {X | δ < |U X i - V X i|}
  have hA : ∀ i, NullMeasurableSet (A i) μ := fun i =>
    nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_pi_iff.mp hU i).sub (aemeasurable_pi_iff.mp hV i)))
  have hs : ∀ i X, 0 ≤ (A i).indicator (fun _ => 2 * C) X := fun i X =>
    indicator_nonneg (fun _ _ => by positivity) X
  have hp : ∀ X, |H X (U X) - H X (V X)| ≤ ε + ∑ i, (A i).indicator (fun _ => 2 * C) X := by
    intro X
    by_cases h : ∀ i, |U X i - V X i| ≤ δ
    · exact le_add_of_le_of_nonneg (hc X _ _ h) (Finset.sum_nonneg fun i _ => hs i X)
    · obtain ⟨i, h⟩ := not_forall.mp h
      have h1 : (A i).indicator (fun _ => 2 * C) X = 2 * C := indicator_of_mem (not_le.mp h) _
      have h2 := Finset.single_le_sum (f := fun j => (A j).indicator (fun _ => 2 * C) X)
        (fun j _ => hs j X) (Finset.mem_univ i)
      have h3 := abs_sub (H X (U X)) (H X (V X))
      have h4 := hb X (U X)
      have h5 := hb X (V X)
      simp only [h1] at h2
      linarith
  have hj : ∀ i, Integrable ((A i).indicator (fun _ => 2 * C)) μ := fun i =>
    (integrable_const (2 * C)).indicator₀ (hA i)
  have hk : Integrable (fun X => ∑ i, (A i).indicator (fun _ => 2 * C) X) μ :=
    integrable_finsetSum _ fun i _ => hj i
  rw [← integral_sub (hi U hU) (hi V hV)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((hi U hU).sub (hi V hV)).abs ((integrable_const ε).add hk) hp).trans ?_
  rw [integral_add' (integrable_const ε) hk, integral_finsetSum _ fun i _ => hj i]
  have h0 : ∫ _ : Field, ε ∂μ = ε := by simp
  have h1 : ∀ i, ∫ X, (A i).indicator (fun _ => 2 * C) X ∂μ = μ.real (A i) * (2 * C) := by
    intro i
    rw [integral_indicator₀ (hA i), setIntegral_const, smul_eq_mul]
  exact (congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun i _ => h1 i)).le

/-- Joint convergence for observables with one modulus of continuity in the vector,
uniform in the field. This includes the uniformly Lipschitz case. -/
theorem uniform {P : ℕ → State} {T : State} (hP : LocalWeak P T)
    {Z : ℕ → Field → Fin k → ℝ} {Y : Field → Fin k → ℝ} {f : ℕ → Fin k → Test}
    (ha : Approximated P T Z Y f) {H : Field → (Fin k → ℝ) → ℝ} (hH : JointObservable H)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ X z w, (∀ i, |z i - w i| ≤ δ) → |H X z - H X w| ≤ ε) :
    Tendsto (fun n => ∫ X, H X (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, H X (Y X) ∂(T : Measure Field))) := by
  obtain ⟨C, hC⟩ := hH.bounded
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := hu (ε/8) (by positivity)
  obtain ⟨q, hq, hs⟩ : ∃ q : ℝ, 0 < q ∧ (k : ℝ) * (q * (2 * C)) ≤ ε/8 := by
    refine ⟨ε / (16 * (C+1) * (k+1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hε.le hC0, mul_nonneg hε.le hk]
  have h1 : ∀ᶠ r in atTop, ∀ i, ∀ᶠ n in atTop,
      (P n : Measure Field).real {X | δ < |Z n X i - X (f r i)|} ≤ q :=
    eventually_all.mpr fun i => ha.discrete i δ hδ q hq
  have h2 : ∀ᶠ r in atTop, ∀ i,
      (T : Measure Field).real {X | δ < |X (f r i) - Y X i|} ≤ q := by
    refine eventually_all.mpr fun i => ?_
    have ht := tendstoInMeasure_iff_measureReal_norm.mp (ha.limit i) δ hδ
    filter_upwards [ht.eventually_lt_const hq] with r hr
    refine (measureReal_mono (fun X hX => ?_)).trans hr.le
    exact (show δ < |X (f r i) - Y X i| from hX).le
  obtain ⟨r, hr, hT⟩ := (h1.and h2).exists
  have hf : ∀ μ : Measure Field, AEMeasurable (fun X : Field => fun i => X (f r i)) μ := fun _ =>
    (Measurable.of_eval fun i => measurable_pi_apply (f r i)).aemeasurable
  have hw := Metric.tendsto_nhds.mp (hP.2.2 _ (hH.test (f r))) (ε/4) (by positivity)
  have hS : ∀ a : Fin k → ℝ, (∀ i, a i ≤ q) → ∑ i, a i * (2 * C) ≤ ε/8 := by
    intro a h
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h i) (by positivity : 0 ≤ 2 * C)).trans ?_
    simpa using hs
  have h3 := (close hH.measurable hC (hf _) ha.limit_measurable (by positivity) hc).trans
    (add_le_add_right (hS _ hT) _)
  filter_upwards [eventually_all.mpr hr, hw] with n hn hw
  have h4 := (close hH.measurable hC (ha.discrete_measurable n) (hf _) (by positivity) hc).trans
    (add_le_add_right (hS _ hn) _)
  rw [Real.dist_eq] at hw ⊢
  rw [abs_lt] at hw ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, hw.1, hw.2]

/-- The uniformly Lipschitz case. -/
theorem lipschitz {P : ℕ → State} {T : State} (hP : LocalWeak P T)
    {Z : ℕ → Field → Fin k → ℝ} {Y : Field → Fin k → ℝ} {f : ℕ → Fin k → Test}
    (ha : Approximated P T Z Y f) {H : Field → (Fin k → ℝ) → ℝ} (hH : JointObservable H)
    {L : ℝ} (hL : ∀ X z w, |H X z - H X w| ≤ L * dist z w) :
    Tendsto (fun n => ∫ X, H X (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, H X (Y X) ∂(T : Measure Field))) := by
  refine uniform hP ha hH fun ε hε => ⟨ε / (|L|+1), by positivity, fun X z w h => ?_⟩
  have hd : dist z w ≤ ε / (|L|+1) := (dist_pi_le_iff (by positivity)).mpr fun i => by
    rw [Real.dist_eq]; exact h i
  calc |H X z - H X w| ≤ L * dist z w := hL X z w
    _ ≤ (|L|+1) * (ε / (|L|+1)) := mul_le_mul (by linarith [le_abs_self L]) hd dist_nonneg
        (by positivity)
    _ = ε := by field_simp

/-- A cutoff in the vector, equal to one on the ball of radius R and to zero
outside the ball of radius R + 1. -/
def cutoff (R : ℝ) (z : Fin k → ℝ) : ℝ := max (min (R + 1 - ‖z‖) 1) 0

theorem cutoff_nonneg (R : ℝ) (z : Fin k → ℝ) : 0 ≤ cutoff R z := le_max_right _ _

theorem cutoff_le_one (R : ℝ) (z : Fin k → ℝ) : cutoff R z ≤ 1 :=
  max_le (min_le_right _ _) zero_le_one

theorem cutoff_eq_one {R : ℝ} {z : Fin k → ℝ} (h : ‖z‖ ≤ R) : cutoff R z = 1 := by
  rw [cutoff, min_eq_right (by linarith), max_eq_left zero_le_one]

theorem cutoff_eq_zero {R : ℝ} {z : Fin k → ℝ} (h : R + 1 ≤ ‖z‖) : cutoff R z = 0 :=
  max_eq_right ((min_le_left _ _).trans (by linarith))

theorem cutoff_continuous (R : ℝ) : Continuous (cutoff R : (Fin k → ℝ) → ℝ) := by
  unfold cutoff
  fun_prop

theorem cutoff_lipschitz (R : ℝ) (z w : Fin k → ℝ) :
    |cutoff R z - cutoff R w| ≤ dist z w := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  rw [show R + 1 - ‖z‖ - (R + 1 - ‖w‖) = -(‖z‖ - ‖w‖) by ring, abs_neg, dist_eq_norm]
  exact abs_norm_sub_norm_le z w

/-- Joint convergence when the modulus of continuity in the vector is uniform in the
field only for bounded vectors. No tightness is assumed. It follows from the
uniform theorem applied to the cutoffs alone. -/
theorem joint {P : ℕ → State} {T : State} (hP : LocalWeak P T)
    {Z : ℕ → Field → Fin k → ℝ} {Y : Field → Fin k → ℝ} {f : ℕ → Fin k → Test}
    (ha : Approximated P T Z Y f) {H : Field → (Fin k → ℝ) → ℝ} (hH : JointObservable H)
    (hu : ∀ R ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ X z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
      dist z w ≤ δ → |H X z - H X w| ≤ ε) :
    Tendsto (fun n => ∫ X, H X (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, H X (Y X) ∂(T : Measure Field))) := by
  obtain ⟨C, hC⟩ := hH.bounded
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hcm : ∀ R, Measurable (cutoff R : (Fin k → ℝ) → ℝ) := fun R =>
    (cutoff_continuous R).measurable
  have hca : ∀ R (z : Fin k → ℝ), |cutoff R z| ≤ 1 := fun R z => by
    rw [abs_of_nonneg (cutoff_nonneg R z)]; exact cutoff_le_one R z
  have cut : ∀ R : ℝ, Tendsto (fun n => ∫ X, cutoff R (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, cutoff R (Y X) ∂(T : Measure Field))) := by
    intro R
    refine lipschitz (H := fun _ => cutoff R) hP ha ⟨?_, ⟨1, fun _ => hca R⟩, ?_⟩ (L := 1)
      fun _ z w => by rw [one_mul]; exact cutoff_lipschitz R z w
    · exact (hcm R).comp measurable_snd
    · exact fun _ _ z w _ _ _ hz => ((cutoff_continuous R).tendsto w).comp hz
  have prod : ∀ R : ℝ, Tendsto
      (fun n => ∫ X, cutoff R (Z n X) * H X (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, cutoff R (Y X) * H X (Y X) ∂(T : Measure Field))) := by
    intro R
    refine uniform (H := fun X z => cutoff R z * H X z) hP ha ⟨?_, ⟨C, fun X z => ?_⟩, ?_⟩ ?_
    · exact ((hcm R).comp measurable_snd).mul hH.measurable
    · rw [abs_mul]
      exact (mul_le_mul (hca R z) (hC X z) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    · exact fun X Y z w hx hy hl hz =>
        (((cutoff_continuous R).tendsto w).comp hz).mul (hH.continuous X Y z w hx hy hl hz)
    · intro ε hε
      obtain ⟨δ, hδ, hc⟩ := hu (R+2) (ε/2) (by positivity)
      let q := min δ (min 1 (ε / (2 * (C+1))))
      have hq : 0 < q := lt_min hδ (lt_min one_pos (by positivity))
      refine ⟨q, hq, fun X z w h => ?_⟩
      have hd : dist z w ≤ q := (dist_pi_le_iff hq.le).mpr fun i => by
        rw [Real.dist_eq]; exact h i
      have hd1 : dist z w ≤ 1 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hd2 : dist z w ≤ ε / (2 * (C+1)) :=
        hd.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hn : |‖z‖ - ‖w‖| ≤ 1 := by
        refine (abs_norm_sub_norm_le z w).trans ?_
        rwa [← dist_eq_norm]
      rw [abs_le] at hn
      by_cases hb : ‖z‖ ≤ R+2 ∧ ‖w‖ ≤ R+2
      · have h1 := hc X z w hb.1 hb.2 (hd.trans (min_le_left _ _))
        have h2 : |cutoff R z * (H X z - H X w)| ≤ ε/2 := by
          rw [abs_mul]
          exact (mul_le_mul (hca R z) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h3 : |(cutoff R z - cutoff R w) * H X w| ≤ ε/2 := by
          rw [abs_mul]
          refine (mul_le_mul ((cutoff_lipschitz R z w).trans hd2)
            ((hC X w).trans (by linarith : C ≤ C+1)) (abs_nonneg _) (by positivity)).trans_eq ?_
          field_simp
        rw [show cutoff R z * H X z - cutoff R w * H X w =
          cutoff R z * (H X z - H X w) + (cutoff R z - cutoff R w) * H X w by ring]
        exact (abs_add_le _ _).trans (by linarith)
      · have hz : R+1 ≤ ‖z‖ ∧ R+1 ≤ ‖w‖ := by
          rcases not_and_or.mp hb with h | h
          · constructor <;> linarith [not_le.mp h]
          · constructor <;> linarith [not_le.mp h]
        rw [cutoff_eq_zero hz.1, cutoff_eq_zero hz.2]
        simpa using hε.le
  -- The error from the cutoff is at most C times the missing mass of the cutoff.
  have err : ∀ (R : ℝ) (μ : Measure Field) [IsProbabilityMeasure μ] (W : Field → Fin k → ℝ),
      AEMeasurable W μ → |(∫ X, H X (W X) ∂μ) - ∫ X, cutoff R (W X) * H X (W X) ∂μ| ≤
        C * (1 - ∫ X, cutoff R (W X) ∂μ) := by
    intro R μ _ W hW
    have hp : AEMeasurable (fun X => (X, W X)) μ := aemeasurable_id.prodMk hW
    have h1 : Integrable (fun X => H X (W X)) μ :=
      Integrable.of_bound (hH.measurable.comp_aemeasurable hp).aestronglyMeasurable C
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hC X (W X))
    have h2 : Integrable (fun X => cutoff R (W X)) μ :=
      Integrable.of_bound ((hcm R).comp_aemeasurable hW).aestronglyMeasurable 1
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hca R (W X))
    have h3 : Integrable (fun X => cutoff R (W X) * H X (W X)) μ :=
      h1.bdd_mul h2.aestronglyMeasurable (c := 1)
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hca R (W X))
    have h4 : C * (1 - ∫ X, cutoff R (W X) ∂μ) = ∫ X, C * (1 - cutoff R (W X)) ∂μ := by
      rw [integral_const_mul, integral_sub (integrable_const 1) h2]
      simp
    rw [← integral_sub h1 h3, h4]
    refine (abs_integral_le_integral_abs).trans (integral_mono (h1.sub h3).abs
      (((integrable_const 1).sub h2).const_mul C) fun X => ?_)
    change |H X (W X) - cutoff R (W X) * H X (W X)| ≤ C * (1 - cutoff R (W X))
    have h5 : 0 ≤ 1 - cutoff R (W X) := sub_nonneg.mpr (cutoff_le_one R _)
    rw [show H X (W X) - cutoff R (W X) * H X (W X) = H X (W X) * (1 - cutoff R (W X)) by ring,
      abs_mul, abs_of_nonneg h5]
    exact mul_le_mul_of_nonneg_right (hC X _) h5
  -- The limiting vector is finite, hence its cutoff mass tends to one.
  have full : Tendsto (fun R : ℕ => ∫ X, cutoff (R : ℝ) (Y X) ∂(T : Measure Field)) atTop
      (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (T : Measure Field))
      (F := fun (R : ℕ) X => cutoff (R : ℝ) (Y X)) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun R => ((hcm R).comp_aemeasurable ha.limit_measurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun R => ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hca R (Y X))
      (ae_of_all _ fun X => by
        obtain ⟨m, hm⟩ := exists_nat_ge ‖Y X‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with R hR
        exact (cutoff_eq_one (hm.trans (Nat.cast_le.mpr hR))).symm)
    simpa using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h1 : Tendsto (fun R : ℕ => C * (1 - ∫ X, cutoff (R : ℝ) (Y X) ∂(T : Measure Field)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub full).const_mul C
  obtain ⟨R, hR⟩ := (h1.eventually_lt_const (by positivity : 0 < ε/4)).exists
  have h2 : Tendsto (fun n => C * (1 - ∫ X, cutoff (R : ℝ) (Z n X) ∂(P n : Measure Field)))
      atTop (𝓝 (C * (1 - ∫ X, cutoff (R : ℝ) (Y X) ∂(T : Measure Field)))) :=
    (tendsto_const_nhds.sub (cut R)).const_mul C
  have h3 := err R T Y ha.limit_measurable
  filter_upwards [h2.eventually_lt_const hR,
    Metric.tendsto_nhds.mp (prod R) (ε/4) (by positivity)] with n hn hw
  have h4 := err R (P n) (Z n) (ha.discrete_measurable n)
  rw [Real.dist_eq] at hw ⊢
  rw [abs_lt] at hw ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, hw.1, hw.2]

/-- Products of a bulk observable and a bounded continuous function of the
observations. No uniform continuity of g is needed. -/
theorem product {P : ℕ → State} {T : State} (hP : LocalWeak P T)
    {Z : ℕ → Field → Fin k → ℝ} {Y : Field → Fin k → ℝ} {f : ℕ → Fin k → Test}
    (ha : Approximated P T Z Y f) {F : Field → ℝ} (hF : ContinuousObservable F)
    {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun n => ∫ X, F X * g (Z n X) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, F X * g (Y X) ∂(T : Measure Field))) := by
  obtain ⟨hm, ⟨C, hC⟩, hc⟩ := hF
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine joint (H := fun X z => F X * g z) hP ha ⟨?_, ⟨C * M, fun X z => ?_⟩, ?_⟩ ?_
  · exact (hm.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  · rw [abs_mul]
    exact mul_le_mul (hC X) (hM z) (abs_nonneg _) hC0
  · exact fun X Y z w hx hy hl hz => (hc X Y hx hy hl).mul ((hg.tendsto w).comp hz)
  · intro R ε hε
    have hu := (isCompact_closedBall (0 : Fin k → ℝ) R).uniformContinuousOn_of_continuous
      hg.continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp hu (ε / (C+1)) (by positivity)
    refine ⟨δ, hδ, fun X z w hz hw hd => ?_⟩
    have h1 := h z (mem_closedBall_zero_iff.mpr hz) w (mem_closedBall_zero_iff.mpr hw) hd
    rw [Real.dist_eq] at h1
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul ((hC X).trans (by linarith : C ≤ C+1)) h1 (abs_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp

end QuarticField.JointTrace
end
