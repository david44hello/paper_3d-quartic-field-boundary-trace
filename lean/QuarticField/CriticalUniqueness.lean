-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalOscillation
public import QuarticField.TestedApprox
public import QuarticField.Recentering
public import QuarticField.TraceFamily
public import QuarticField.PairConsequences
public import QuarticField.WeakMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff

namespace QuarticField.Critical
open Cut Inputs BoundaryCost LatticeGibbs.Quartic

variable {p : Parameters} {n s R : ℕ}

open ExteriorTests
variable {D : Set Space} {T P : State} {F H : Field → ℝ}

theorem outer_test (hD : Metric.ball (0 : Space) (R:ℝ) ⊆ D)
    (hH : Test01 (chart s ∩ exterior D) H)
    (φ : Torus n s → ℝ) :
    H (torusField n s (Split.join (inner R) 0 (Split.right (inner R) φ))) =
      H (torusField n s φ) := by
  induction hH with
  | zero => rfl
  | compl _ ih => exact congrArg (1 - ·) ih
  | sup _ _ ih ij => exact congrArg₂ max ih ij
  | @ramp k f hf a m =>
    apply congrArg (Ramp.product a m Finset.univ)
    funext i
    unfold torusField
    congr 1
    apply tsum_congr
    intro z
    by_cases hz : f i (point n z) = 0
    · rw [hz,zero_mul,zero_mul]
    obtain ⟨h1,h2⟩ := (hf i).1 (subset_tsupport _ hz)
    rw [chart,Metric.mem_ball,dist_zero_right] at h1
    have ha := mesh_pos n
    have hr : 2 * Geometry.radius z < period n s := by
      have hv : 2 * (Geometry.radius z:ℝ) < (period n s:ℝ) := by
        apply lt_of_mul_lt_mul_left _ ha.le
        rw [Geometry.mesh_period]
        linarith only [h1,Recenter.radius n z]
      exact_mod_cast hv
    have hne : ¬inner R (wrap n s z) := by
      rw [inner,unroll (x := wrap n s z) (fun _ => rfl) hr]
      intro h
      apply h2
      apply subset_closure
      apply hD
      rw [Metric.mem_ball,dist_zero_right,← physical n R]
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) ha)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [point,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
      apply mul_le_mul_of_nonneg_left _ ha.le
      exact_mod_cast (show |z j| ≤ (Geometry.radius z:ℤ) by
        rw [← Int.natCast_natAbs]
        exact_mod_cast radius_le.mp (le_refl (Geometry.radius z)) j)
    exact congrArg (f i (point n z) * ·)
      (Split.join_right (inner R) 0 (Split.right (inner R) φ) ⟨wrap n s z,hne⟩)

theorem finite_test (p : Parameters) (hD : Metric.ball (0 : Space) (R:ℝ) ⊆ D)
    (hH : Test01 (chart s ∩ exterior D) H) (hf : IncreasingCylinder F)
    {M δ : ℝ} (hb : ∀ X, |F X| ≤ M) (hd : 0 ≤ δ)
    (h : ∀ y ∈ good n s R, |readMean p F y - readMean p F (upper n s R)| ≤ δ) :
    |(∫ φ, F (torusField n s φ) * H (torusField n s φ) ∂critLaw p n s) -
      readMean p F (upper n s R) * ∫ φ, H (torusField n s φ) ∂critLaw p n s| ≤
      δ * (∫ φ, H (torusField n s φ) ∂critLaw p n s) +
        2*M*(critLaw p n s).real (goodEvent n s R)ᶜ := by
  have := law_prob p n s
  let A := inner (n := n) (s := s) R
  let J := interaction n (@adj (ZMod (period n s)) _)
  let r := fun _ : Torus n s => 6*mesh n + mesh n^3*bareCritical p n
  let l := fun _ : Torus n s => p.coupling * mesh n ^ 3
  let W := fun y : Exterior n s R => H (torusField n s (Split.join A 0 y))
  have hw : Measurable W := hH.basic.1.comp ((measurable_torusField _ _).comp
    ((Split.split A).symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have he (φ) : W (Split.right A φ) = H (torusField n s φ) := outer_test hD hH φ
  have hu (y) : |W y| ≤ 1 := (abs_of_nonneg (hH.basic.2 _).1).le.trans (hH.basic.2 _).2
  have hl : ∀ i, 0 < l i := fun _ => mul_pos p.positive (pow_pos (mesh_pos _) _)
  have hm := (PinOrder.meas hf).comp (measurable_torusField n s)
  have eq := Split.block_conditional A J 0 r l (Cut.bonds_symm n) hl hm
    (fun φ => hb (torusField n s φ)) hw hu
  simp_rw [he] at eq
  have eq' : (∫ φ, F (torusField n s φ) * H (torusField n s φ) ∂critLaw p n s) =
      ∫ φ, readMean p F (Split.right A φ) * H (torusField n s φ) ∂critLaw p n s := eq
  rw [eq']
  exact weighted_error ((Split.kernel_measurable A J 0 r l hl hm).comp (Split.right_measurable A))
    (hH.basic.1.comp (measurable_torusField n s)) (fun φ => hH.basic.2 _)
    (fun φ => read_bound p hb (Split.right A φ)) (read_bound p hb (upper n s R))
    hd (goodEvent_measurable n s R) (fun φ hφ => h _ hφ)

/-- A single subsequential limit of the upper pins works for every
bounded exterior test. The center is independent of the DLR state. -/
theorem continuum_test (spin : SpinInequalities) (hz : CriticalScales p)
    (ht : Reference p s T) (h0 : p.field = 0)
    (hd : PeriodicMass.diagonalBound p s p.mass) (hm : Tendsto (adjusted p) atTop (𝓝 p.mass))
    (hD : Metric.ball (0 : Space) (R:ℝ) ⊆ D) (hf : IncreasingCylinder F)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ n in atTop, ∀ y ∈ good n s R, |readMean p F y - readMean p F (upper n s R)| ≤ δ) :
    ∃ c : ℝ, ∀ H, Test01 (chart s ∩ exterior D) H →
      |(∫ X, F X * H X ∂T.toMeasure) - c * expectation T H| ≤ δ * expectation T H := by
  obtain ⟨M,_,hb⟩ := hf.bound
  let u := fun n => readMean p F (upper n s R)
  obtain ⟨c,_,σ,hσ,hu⟩ := isCompact_Icc.tendsto_subseq (x := u)
    (fun n => abs_le.mp (read_bound p hb (upper n s R)))
  refine ⟨c,fun H hH => ?_⟩
  have h1 : ContinuousObservable H :=
    ⟨hH.basic.1,⟨1,fun X => (abs_of_nonneg (hH.basic.2 X).1).le.trans (hH.basic.2 X).2⟩,
      fun _ _ hx hy hl => hH.limit hx hy hl⟩
  have h2 : ContinuousObservable (fun X => F X * H X) := SoftOrder.signed_test true hf hH
  have t1 := (critical_limit ht h0 hd hm h1).comp hσ.tendsto_atTop
  have t2 := (critical_limit ht h0 hd hm h2).comp hσ.tendsto_atTop
  have t3 := ((bad_zero spin hz s R).comp hσ.tendsto_atTop).const_mul (2*M)
  rw [mul_zero] at t3
  refine le_of_tendsto_of_tendsto (t2.sub (hu.mul t1)).abs
    (by simpa only [add_zero,Function.comp_apply] using (t1.const_mul δ).add t3 :
      Tendsto (fun i => δ * (∫ φ, H (torusField (σ i) s φ) ∂critLaw p (σ i) s) +
        2*M*(critLaw p (σ i) s).real (goodEvent (σ i) s R)ᶜ) atTop (𝓝 (δ * expectation T H))) ?_
  exact (hσ.tendsto_atTop.eventually h).mono fun i hi => finite_test p hD hH hf hb hδ hi

open ProbabilityTheory
open scoped MeasureTheory

/-- Integrating the defining equations on events gives the interior
marginal as the trace mixture. -/
theorem dlr_integral {U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    [IsMarkovKernel k] (hγ : Measurable γ) (hc : conditionalLaw P D U γ k)
    {g : Inside D → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    expectation P (g ∘ observe D) =
      ∫ X, ∫ x, g x ∂k (γ X) ∂P.toMeasure := by
  let κ := fun X => k (γ X)
  have hκ : Measurable κ := k.measurable.comp hγ
  have he : P.toMeasure.map (observe D) = P.toMeasure.bind κ := by
    ext A ha
    rw [Measure.map_apply (measurable_observe D) ha,Measure.bind_apply ha hκ.aemeasurable]
    have ht : (∫ X, (κ X).real A ∂P.toMeasure) = P.toMeasure.real (observe D ⁻¹' A) := by
      rw [integral_congr_ae (hc A ha),integral_condExp (regionSigma_le U)]
      exact integral_indicator_one (measurable_observe D ha)
    have hi : Integrable (fun X => (κ X).real A) P.toMeasure :=
      integrable_condExp.congr (hc A ha).symm
    have hl := ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => measureReal_nonneg)
    rw [ht,ofReal_measureReal] at hl
    exact hl.trans (lintegral_congr fun X => ofReal_measureReal (μ := k (γ X)) (s := A))
  have hi : Integrable g (P.toMeasure.map (observe D)) := Integrable.of_bound
    hg.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hb x)
  have hj (X : Field) : Integrable g (k (γ X)) := Integrable.of_bound
    hg.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hb x)
  let v := fun X => ∫ x, g x ∂k (γ X)
  have hv : Measurable v :=
    (hg.stronglyMeasurable.integral_kernel (κ := k)).measurable.comp hγ
  have hvb (X : Field) : ‖v X‖ ≤ M := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := k (γ X)) (f := g) (C := M) (ae_of_all _ fun x => by simpa using hb x)
  have hv' := Integrable.of_bound (μ := P.toMeasure) hv.aestronglyMeasurable M (ae_of_all _ hvb)
  have hn (x) : 0 ≤ g x + M := by linarith only [(abs_le.mp (hb x)).1]
  have hvn (X) : 0 ≤ v X + M := by
    have ht := hvb X
    rw [Real.norm_eq_abs] at ht
    linarith only [(abs_le.mp ht).1]
  have eq : (∫ x, g x + M ∂P.toMeasure.map (observe D)) = ∫ X, v X + M ∂P.toMeasure := by
    have hm : Measurable (fun x => g x + M) := hg.add measurable_const
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
      (hg.add measurable_const).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hvn)
        (hv.add measurable_const).aestronglyMeasurable,he,
      Measure.lintegral_bind hκ.aemeasurable hm.ennreal_ofReal.aemeasurable]
    apply congrArg ENNReal.toReal
    refine lintegral_congr fun X => ?_
    have hX := ofReal_integral_eq_lintegral_ofReal ((hj X).add (integrable_const M))
      (ae_of_all _ hn)
    simp only [Pi.add_apply,integral_add (hj X) (integrable_const M),
      integral_const,probReal_univ,one_smul] at hX
    exact hX.symm
  have : IsProbabilityMeasure (P.toMeasure.map (observe D)) := by
    constructor
    rw [Measure.map_apply (measurable_observe D) MeasurableSet.univ,preimage_univ,measure_univ]
  rw [integral_add hi (integrable_const M),integral_add hv' (integrable_const M),
    integral_const,integral_const,probReal_univ,probReal_univ,
    integral_map (measurable_observe D).aemeasurable hg.aestronglyMeasurable] at eq
  exact add_right_cancel eq

theorem test_events {W : Set Space} (ht : FieldLaw T) (hw : IsOpen W)
    (hf : ContinuousObservable F) {c δ : ℝ}
    (h : ∀ H, Test01 W H →
      |(∫ X, F X * H X ∂T.toMeasure) - c * expectation T H| ≤ δ * expectation T H)
    (A : Set Field) (ha : MeasurableSet[regionSigma W] A) :
    (∫ _X in A, (c-δ) ∂T.toMeasure) ≤ (∫ X in A, F X ∂T.toMeasure) ∧
    (∫ X in A, F X ∂T.toMeasure) ≤ (∫ _X in A, (c+δ) ∂T.toMeasure) := by
  constructor
  · refine (events ht hw (integrable_const (c-δ)) (Weak.obs_int hf) (ε := 0) ?_ A ha).trans_eq
      (add_zero _)
    intro H hh
    rw [integral_const_mul,sub_mul]
    have hl := (abs_le.mp (h H hh)).1
    unfold expectation at hl
    linarith only [hl]
  · refine (events ht hw (Weak.obs_int hf) (integrable_const (c+δ)) (ε := 0) ?_ A ha).trans_eq
      (add_zero _)
    intro H hh
    rw [integral_const_mul,add_mul]
    have hu := (abs_le.mp (h H hh)).2
    unfold expectation at hu
    linarith only [hu]

theorem on_trace {W U : Set Space} (hsub : W ⊆ U) (hw : IsOpen W)
    {γ : TraceMap} {k : InteriorKernel D} [IsMarkovKernel k] (hγ : Measurable γ)
    (hr : ReadFrom T W γ) {L : Kernel Field Field} (hl : resamplingLaw T D U γ k L)
    (ht : FieldLaw T) {g : Inside D → ℝ} (hg : Measurable g)
    (hf : ContinuousObservable (g ∘ observe D)) {c δ : ℝ}
    (h : ∀ H, Test01 W H →
      |(∫ X, g (observe D X) * H X ∂T.toMeasure) - c * expectation T H| ≤ δ * expectation T H) :
    ∀ᵐ t ∂T.toMeasure.map γ, (∫ x, g x ∂k t) ∈ Icc (c-δ) (c+δ) := by
  let v := fun t => ∫ x, g x ∂k t
  have hv : Measurable v := (hg.stronglyMeasurable.integral_kernel (κ := k)).measurable
  have he : v ∘ γ =ᵐ[T.toMeasure] T.toMeasure[g ∘ observe D | regionSigma U] := by
    refine EventuallyEq.trans ?_ (hl.2.2.2 _ hf.1 hf.2.1)
    filter_upwards [hl.2.2.1] with X hx
    unfold Function.comp v
    rw [← hx, integral_map (measurable_observe D).aemeasurable hg.aestronglyMeasurable]
  have hi : Integrable (v ∘ γ) T.toMeasure := integrable_condExp.congr he.symm
  have hm : Measurable[traceSigma γ] (v ∘ γ) := hv.comp (Measurable.of_comap_le le_rfl)
  have hi' := hi.trim hγ.comap_le hm.stronglyMeasurable
  have hb (A : Set Field) (ha : MeasurableSet[traceSigma γ] A) :
      (∫ X in A, (c-δ) ∂T.toMeasure) ≤ (∫ X in A, (v ∘ γ) X ∂T.toMeasure) ∧
      (∫ X in A, (v ∘ γ) X ∂T.toMeasure) ≤ (∫ X in A, (c+δ) ∂T.toMeasure) := by
    obtain ⟨B,hB,hab⟩ := hr.inclusion _ ha
    rw [Measure.restrict_congr_set hab,integral_congr_ae (ae_restrict_of_ae he),
      setIntegral_condExp (regionSigma_le U) (Weak.obs_int hf) (regionSigma_mono hsub _ hB)]
    exact test_events ht hw hf h B hB
  apply (ae_map_iff hγ.aemeasurable (hv measurableSet_Icc)).mpr
  apply ae_of_ae_trim hγ.comap_le
  have lower : (fun _ => c-δ) ≤ᵐ[T.toMeasure.trim hγ.comap_le] v ∘ γ := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hi' ?_
    intro A ha _
    rw [← setIntegral_trim hγ.comap_le stronglyMeasurable_const ha,
      ← setIntegral_trim hγ.comap_le hm.stronglyMeasurable ha]
    exact (hb A ha).1
  have upper' : v ∘ γ ≤ᵐ[T.toMeasure.trim hγ.comap_le] (fun _ => c+δ) := by
    refine ae_le_of_forall_setIntegral_le hi' (integrable_const _) ?_
    intro A ha _
    rw [← setIntegral_trim hγ.comap_le stronglyMeasurable_const ha,
      ← setIntegral_trim hγ.comap_le hm.stronglyMeasurable ha]
    exact (hb A ha).2
  exact lower.and upper'

theorem chart_read {γ : TraceMap} {family : Set State} (h : SharpTrace D family γ)
    (ht : T ∈ family) (hs : closure D ⊆ chart s) :
    ReadFrom T (chart s ∩ exterior D) γ := by
  obtain ⟨f,_,hf⟩ := h.2.2
  apply CommonTrace.readFrom_of_tests
  intro i
  obtain ⟨⟨g,hg⟩,hlim⟩ := hf i (exterior D) (Or.inr rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.2.1 (chart s) Metric.isOpen_ball
    (inter_subset_right.trans (frontier_subset_closure.trans hs)))
  exact ⟨fun n => g (n+N), fun n => subset_inter (hN (n+N) (by omega)) (hg.1 _),
    (hlim g hg T ht).comp (tendsto_add_atTop_nat N)⟩

variable {K : Specification}

theorem state_interval {D : Domain} (hp : DLR p K P) (hγ : Measurable (K.trace D))
    [IsMarkovKernel (K.inside D)] {g : Inside D.val → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ Y, |g Y| ≤ M) {a b : ℝ}
    (hac : P.toMeasure.map (K.trace D) ≪ T.toMeasure.map (K.trace D))
    (hv : ∀ᵐ t ∂T.toMeasure.map (K.trace D), (∫ x, g x ∂K.inside D t) ∈ Icc a b) :
    expectation P (g ∘ observe D.val) ∈ Icc a b := by
  rw [dlr_integral hγ (hp.2 D) hg hb]
  have hm := (hg.stronglyMeasurable.integral_kernel (κ := K.inside D)).measurable
  have he := (ae_map_iff hγ.aemeasurable (hm measurableSet_Icc)).mp (hac.ae_le hv)
  have hi : Integrable (fun X => ∫ x, g x ∂K.inside D (K.trace D X)) P.toMeasure := by
    refine Integrable.of_bound (hm.comp hγ).aestronglyMeasurable M (ae_of_all _ fun X => ?_)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := K.inside D (K.trace D X)) (f := g) (C := M)
      (ae_of_all _ fun x => by simpa using hb x)
  have hlo := integral_mono_ae (integrable_const a) hi (he.mono fun _ hx => hx.1)
  have hhi := integral_mono_ae hi (integrable_const b) (he.mono fun _ hx => hx.2)
  simpa only [mem_Icc,integral_const,probReal_univ,one_smul] using And.intro hlo hhi

theorem large_chart (D : Domain) (N : ℕ) :
    ∃ s ≥ N, (∃ j : ℕ, side s = 2 ^ j) ∧ closure D.val ⊆ chart s := by
  obtain ⟨r,hr⟩ := D.property.2.closure.subset_closedBall (0 : Space)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max r (N:ℝ)) (show (1:ℝ) < 2 by norm_num)
  have hj' : N < 2 ^ j := by exact_mod_cast (le_max_right _ _).trans_lt hj
  have eq : 2^j - 1 + 1 = (2:ℕ)^j := by omega
  refine ⟨2^j-1,by omega,⟨j+1,?_⟩,hr.trans (Metric.closedBall_subset_ball ?_)⟩
  · rw [side,eq,pow_succ,mul_comm]
  · rw [side,eq]
    push_cast
    linarith [(le_max_left _ _).trans_lt hj]

theorem supported {F : Field → ℝ} (hf : IncreasingCylinder F) :
    ∀ᶠ R : ℕ in atTop, ∀ D : Domain, Metric.ball (0 : Space) (R:ℝ) ⊆ D.val →
      ∃ g : Inside D.val → ℝ, Measurable g ∧ (∃ M, ∀ x, |g x| ≤ M) ∧
        F = g ∘ observe D.val := by
  obtain ⟨k,f,g,_,_,hg,⟨M,hM⟩,rfl⟩ := hf
  choose r hr using fun i => (show IsCompact (tsupport (f i)) from
    (f i).hasCompactSupport).isBounded.subset_closedBall 0
  filter_upwards [eventually_all.mpr (fun i => tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (r i)))] with R hR
  intro D hD
  let t : Fin k → ↥(regionTests D.val) := fun i =>
    ⟨f i,(hr i).trans ((Metric.closedBall_subset_ball (hR i)).trans hD)⟩
  exact ⟨fun Y => g (fun i => Y (t i)), hg.continuous.measurable.comp
    (Measurable.of_eval fun i => measurable_pi_apply (t i)),⟨M,fun Y => (hM _).1⟩,rfl⟩

/-- Critical comparison through the common conditional kernel. No
approximation by deterministic extreme pins is used. -/
theorem compare (spin : SpinInequalities) (add : EnlargeMean) (hz : CriticalScales p)
    (h0 : p.field = 0) (hd : ∀ s, PeriodicMass.diagonalBound p s p.mass)
    (hm : Tendsto (adjusted p) atTop (𝓝 p.mass))
    (common : CommonLaws p K) (density : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (domains : ∀ R : ℕ, ∃ D : Domain, Metric.ball (0 : Space) (R:ℝ) ⊆ D.val)
    {Q : State} (hp : DLR p K P) (hq : DLR p K Q) : Below P Q := by
  refine Below.iff_expectation.mpr fun F hf => le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨R,hR,hf'⟩ := ((oscillation spin add hz hf _ (half_pos he)).and (supported hf)).exists
  obtain ⟨D,hD⟩ := domains R
  obtain ⟨g,hg,⟨M,hM⟩,rfl⟩ := hf' D hD
  obtain ⟨N,href,hk⟩ := common
  obtain ⟨s,hs,hpow,hchart⟩ := large_chart D (N+8*R)
  have hs' : N ≤ s := by omega
  have hside : 8*R ≤ side s := by unfold side; omega
  obtain ⟨T,ht⟩ := (href s hs' hpow).exists
  have enc : Encloses D.val s := ⟨0,hchart⟩
  have ht' : T ∈ referenceFamily p D N := ⟨s,hs',enc,ht⟩
  have tr := (hk D).1
  have : IsMarkovKernel (K.inside D) := (hk D).2.2.1.1
  obtain ⟨c,hc⟩ := continuum_test spin hz ht h0 (hd s) hm hD hf
    (half_pos he).le (hR.mono fun n hn => (hn s hside).2)
  have hv := on_trace (CommonTrace.period_free hchart)
    (Metric.isOpen_ball.inter isClosed_closure.isOpen_compl) tr.1
    (chart_read tr (Or.inl (Or.inl ht')) hchart) ((hk D).2.1 s hs' enc T ht).2.1
    ht.2.1 hg hf.observable hc
  have bound (S) (hS : DLR p K S) := state_interval hS tr.1 hg hM
    (hS.1.trace_ac density hex enc ht tr (Or.inr hS.1) (Or.inl (Or.inl ht'))) hv
  linarith only [(bound P hp).2,(bound Q hq).1]

/-- Endpoint uniqueness at zero field. The critical mass limit and
diagonal comparison come from the earlier threshold and pair results. -/
theorem uniqueness_of_domains (spin : SpinInequalities) (pair : PairInequalities)
    (add : EnlargeMean) (hz : CriticalScales p) (bound : ReferencePair.Bound p)
    (h0 : p.field = 0) (hmass : p.mass = criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (common : CommonLaws p K) (density : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (domains : ∀ R : ℕ, ∃ D : Domain, Metric.ball (0 : Space) (R:ℝ) ⊆ D.val) :
    ∃! P, DLR p K P := by
  rw [← hmass] at hm
  obtain ⟨P,hp⟩ := hex
  have hdlr := hp.dlr density common
  refine ⟨P,hdlr,fun Q hq => Orthants.antisymm hq.1.1 hdlr.1.1 ?_ ?_⟩
  · exact compare spin add hz h0 (bound.diagonal pair _) hm common density ⟨P,hp⟩ domains hq hdlr
  · exact compare spin add hz h0 (bound.diagonal pair _) hm common density ⟨P,hp⟩ domains hdlr hq

/-- A smooth quadratic sublevel set contains the prescribed max-norm cube. -/
theorem domain_exists (R : ℕ) :
    ∃ D : Domain, Metric.ball (0 : Space) (R:ℝ) ⊆ D.val := by
  let q := fun x : Space => ∑ i, (x i)^2
  let a := 3*(R:ℝ)^2+1
  let D := {x | q x < a}
  have ha : 0 < a := by unfold a; positivity
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have ho : IsOpen D := isOpen_lt hq.continuous continuous_const
  have hb : Bornology.IsBounded D := by
    apply (Metric.isBounded_closedBall (x := (0 : Space)) (r := √a)).subset
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg a)]
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (show q x < a from hx).le)
  have hr : Regular D := by
    refine ⟨ho,fun x hx => ?_⟩
    have he : q x = a := by
      have hle : q x ≤ a := closure_minimal (show D ⊆ {x | q x ≤ a} from
        fun y h => (show q y < a from h).le) (isClosed_le hq.continuous continuous_const) hx.1
      exact le_antisymm hle (le_of_not_gt fun h => hx.2 (by rw [ho.interior_eq]; exact h))
    let g := fun y => q y - a
    have hg : ContDiff ℝ 2 g := hq.sub contDiff_const
    refine ⟨g,univ,univ_mem,hg.contDiffOn,sub_eq_zero.mpr he,?_,fun y _ =>
      (sub_neg : q y - a < 0 ↔ q y < a).symm⟩
    intro hz
    have hder := (hg.differentiable (by norm_num) x).hasFDerivAt
    rw [hz] at hder
    have ht := (hasDerivAt_id' (1:ℝ)).smul_const x
    have hder' : HasFDerivAt g (0 : Space →L[ℝ] ℝ) ((1:ℝ) • x) := by simpa using hder
    have hl := hder'.comp_hasDerivAt (1:ℝ) ht
    have eq : g ∘ (fun t : ℝ => t • x) = fun t : ℝ => t^2 * a - a := by
      ext t
      simp only [Function.comp_apply,g,q,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
      rw [show ∑ i, x i ^ 2 = a from he]
    rw [eq] at hl
    have hu := hl.unique ((((hasDerivAt_id' (1:ℝ)).fun_pow 2).mul_const a).sub_const a)
    simp at hu
    linarith
  refine ⟨⟨D,hr,hb⟩,fun x hx => ?_⟩
  rw [Metric.mem_ball,dist_zero_right] at hx
  change q x < a
  have hle : q x ≤ ∑ _i : Fin 3, (R:ℝ)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx.le) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hle
  exact hle.trans_lt (lt_add_one _)

theorem uniqueness (spin : SpinInequalities) (pair : PairInequalities)
    (add : EnlargeMean) (hz : CriticalScales p) (bound : ReferencePair.Bound p)
    (h0 : p.field = 0) (hmass : p.mass = criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (common : CommonLaws p K) (density : UniformDensities p) (hex : ∃ Q, BoxLimit p Q) :
    ∃! P, DLR p K P :=
  uniqueness_of_domains spin pair add hz bound h0 hmass hm common density hex domain_exists

end QuarticField.Critical
end
