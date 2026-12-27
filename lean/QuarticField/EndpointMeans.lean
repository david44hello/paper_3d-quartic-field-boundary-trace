-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ColdProjection
public import QuarticField.ReferenceCompare
public import QuarticField.TranslateTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace EndpointMeans
open scoped ContDiff NNReal Pointwise RealInnerProductSpace

variable {P Q : State} {f : Test}

private theorem arctan_lipschitz : LipschitzWith 1 Real.arctan := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (Real.hasDerivAt_arctan x).differentiableAt) fun x => ?_
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm, NNReal.coe_one, (Real.hasDerivAt_arctan x).deriv,
    Real.norm_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg x))

private theorem arctan_limit (h : Integrable (fun X => X f) P.toMeasure) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ X, Real.arctan (t * X f) ∂P.toMeasure)
      (𝓝[>] 0) (𝓝 (∫ X, X f ∂P.toMeasure)) := by
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun X => |X f|)
    (Eventually.of_forall fun t => (measurable_const.mul
      (Real.continuous_arctan.measurable.comp
        (measurable_const.mul (measurable_pi_apply f)))).aestronglyMeasurable)
    ?_ h.abs (ae_of_all _ fun X => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    refine ae_of_all _ fun X => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    refine (mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (by positivity)).trans ?_
    rw [abs_mul, inv_mul_cancel_left₀ (abs_pos.mpr ht'.ne').ne']
  · have hd := (Real.hasDerivAt_arctan (0 * X f)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).mul_const (X f))
    simpa [Function.comp_def, smul_eq_mul] using hd.tendsto_slope_zero_right

/-- Bounded smooth increasing cylinders compare the first moments of
every integrable nonnegative test smear by rescaling the arctangent. -/
theorem integral_le (h : Below P Q) (hf : ∀ x, 0 ≤ f x)
    (hp : Integrable (fun X => X f) P.toMeasure)
    (hq : Integrable (fun X => X f) Q.toMeasure) :
    (∫ X, X f ∂P.toMeasure) ≤ ∫ X, X f ∂Q.toMeasure := by
  refine le_of_tendsto_of_tendsto (arctan_limit hp) (arctan_limit hq) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let F := fun x : Fin 1 → ℝ => Real.arctan (t * x 0)
  have lip : LipschitzWith (1 * ‖t‖₊) F := by
    apply arctan_lipschitz.comp
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← mul_sub, norm_mul, coe_nnNorm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) 0) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht'.le)
  refine h 1 (fun _ => f) (fun _ => hf) F
    (fun _ _ hxy => Real.arctan_strictMono.monotone
      (mul_le_mul_of_nonneg_left (hxy 0) ht'.le))
    (Real.contDiff_arctan.comp (contDiff_const.mul
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0))) ?_
  refine ⟨max (Real.pi / 2) ↑(1 * ‖t‖₊), fun x => ⟨le_max_of_le_left ?_,
    le_max_of_le_right (norm_fderiv_le_of_lipschitz ℝ lip)⟩⟩
  exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le

/-- Pairing the linear map of smears with the constant one in L²
avoids any simultaneous almost sure linearity assertion. -/
private theorem linear_expectation (hP : FieldLaw P)
    (h₂ : ∀ f : Test, MemLp (fun X => X f) 2 P.toMeasure) :
    ∃ L : Test →ₗ[ℝ] ℝ, ∀ f, L f = ∫ X, X f ∂P.toMeasure := by
  have h : MemLp (fun _ : Field => (1 : ℝ)) 2 P.toMeasure := memLp_const _
  let Y := h.toLp _
  refine ⟨(innerₛₗ ℝ Y).comp (ColdProjection.smear hP h₂), fun f => ?_⟩
  change ⟪Y, ColdProjection.smear hP h₂ f⟫ = _
  rw [ColdProjection.inner_smear]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with X hX
  change X f * Y X = X f
  rw [show Y X = 1 from hX, mul_one]

/-- Descend a bounded functional to the image of a linear map and
extend it continuously to the ambient normed space. -/
private theorem extend {V E : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : V →ₗ[ℝ] E)
    (L : V →ₗ[ℝ] ℝ) (C : ℝ) (hb : ∀ v, ‖L v‖ ≤ C * ‖e v‖) :
    ∃ M : E →L[ℝ] ℝ, ∀ v, M (e v) = L v := by
  have hk : LinearMap.ker e.rangeRestrict ≤ LinearMap.ker L := by
    intro v hv
    have hz : e v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    have h := hb v
    rw [hz, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let A := LinearMap.liftOfSurjective (M₃ := ℝ) e.surjective_rangeRestrict
  let F := A ⟨L,hk⟩
  have he : F.comp e.rangeRestrict = L := congrArg Subtype.val (A.symm_apply_apply ⟨L,hk⟩)
  have hf (v) : F (e.rangeRestrict v) = L v := DFunLike.congr_fun he v
  have bound (x : LinearMap.range e) : ‖F x‖ ≤ C * ‖x‖ := by
    obtain ⟨v,rfl⟩ := e.surjective_rangeRestrict x
    rw [hf]
    exact hb v
  obtain ⟨M,hM,_⟩ := exists_extension_norm_eq (LinearMap.range e) (F.mkContinuous C bound)
  exact ⟨M,fun v => (hM (e.rangeRestrict v)).trans (hf v)⟩

variable {L : Test →ₗ[ℝ] ℝ}

/-- On tests supported in a fixed compact set, positivity bounds the
functional by the sup norm times its value on a single cutoff. -/
private theorem local_extension (pos : ∀ f : Test, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    {K : Set Space} [CompactSpace K] (hK : IsCompact K) :
    ∃ M : C(K, ℝ) →L[ℝ] ℝ, ∀ f ∈ regionTests K, M (Tests.restrict K f) = L f := by
  obtain ⟨U,hu,hku,_,hc⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  obtain ⟨b,hb,hr,hs,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu hK.isClosed hku
  have hbc : HasCompactSupport b := by
    change IsCompact (closure (Function.support b))
    rwa [hs]
  let u : Test := ⟨b,hb,hbc,fun _ _ => trivial⟩
  let V : Submodule ℝ Test :=
    { carrier := regionTests K
      zero_mem' := by simp [regionTests]
      add_mem' := fun {f g} hf hg => (tsupport_add f g).trans (union_subset hf hg)
      smul_mem' := fun c f hf => (tsupport_smul_subset_right (fun _ => c) f).trans hf }
  let e : V →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun f => Tests.restrict K f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices ∀ f : V, ‖L f.val‖ ≤ L u * ‖e f‖ by
    obtain ⟨M,hm⟩ := extend e (L.domRestrict V) (L u) this
    exact ⟨M,fun f hf => hm ⟨f,hf⟩⟩
  intro f
  have bound (x : Space) : |f.val x| ≤ ‖e f‖ * u x := by
    by_cases hx : x ∈ K
    · rw [show u x = 1 from (hone x).mp hx, mul_one, ← Real.norm_eq_abs]
      exact (e f).norm_coe_le_norm ⟨x,hx⟩
    have hz : x ∉ tsupport f.val := fun h => hx ((show tsupport f.val ⊆ K from f.property) h)
    rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
    exact mul_nonneg (norm_nonneg _) (hr (mem_range_self x)).1
  have h₁ := pos (‖e f‖ • u + f.val) fun x =>
    neg_le_iff_add_nonneg'.mp (abs_le.mp (bound x)).1
  have h₂ := pos (‖e f‖ • u - f.val) fun x => sub_nonneg.mpr (abs_le.mp (bound x)).2
  rw [map_add, map_smul, smul_eq_mul] at h₁
  rw [map_sub, map_smul, smul_eq_mul] at h₂
  rw [Real.norm_eq_abs, mul_comm, abs_le]
  exact ⟨by linarith only [h₁], sub_nonneg.mp h₂⟩

private def weighted (K : Set Space) (f g : Test) (y : Space) : C(K, ℝ) :=
  g y • Tests.restrict K (translateTest y f)

private theorem integrable_weighted (K : Set Space) [CompactSpace K] (f g : Test) :
    Integrable (weighted K f g) := by
  let F : C(Space × K, ℝ) :=
    ⟨fun p => f (p.2.val + -p.1), f.continuous.comp (by fun_prop)⟩
  exact (g.continuous.smul F.curry.continuous).integrable_of_hasCompactSupport
    g.hasCompactSupport.smul_right

private theorem average {K : Set Space} [CompactSpace K] (M : C(K, ℝ) →L[ℝ] ℝ)
    (hm : ∀ f ∈ regionTests K, M (Tests.restrict K f) = L f)
    (inv : ∀ y f, L (translateTest y f) = L f)
    (f g : Test) (hk : tsupport f + tsupport g ⊆ K) :
    M (∫ y, weighted K f g y) = L f * ∫ y, g y := by
  rw [← M.integral_comp_comm (integrable_weighted K f g), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change M (g y • Tests.restrict K (translateTest y f)) = L f * g y
  rw [map_smul, smul_eq_mul, mul_comm]
  by_cases hy : y ∈ tsupport g
  · rw [hm _ ((translateTest_support f hy).trans hk), inv]
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

/-- Average translates of each test with the other as weight. Both
averages are the same convolution on their common compact support. -/
theorem proportional (pos : ∀ f : Test, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (inv : ∀ y f, L (translateTest y f) = L f) (f g : Test) :
    L f * (∫ y, g y) = L g * ∫ y, f y := by
  let K := tsupport f + tsupport g
  have hk : IsCompact K := f.hasCompactSupport.isCompact.add g.hasCompactSupport.isCompact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨M,hm⟩ := local_extension pos hk
  rw [← average M hm inv f g Subset.rfl,
    ← average M hm inv g f (by rw [add_comm])]
  congr 1
  ext x
  rw [ContinuousMap.integral_apply (integrable_weighted K f g),
    ContinuousMap.integral_apply (integrable_weighted K g f)]
  change (∫ y, g y * f (x.val - y)) = ∫ y, f y * g (x.val - y)
  rw [← integral_sub_left_eq_self (fun y => f y * g (x.val - y)) volume x.val]
  simp_rw [sub_sub_cancel, mul_comm (g _) (f _)]

/-- The invariant upper state dominates a state of positive mean.
The comparison makes its expectation positive on nonnegative tests
and bounds its mean below by the given mean. -/
theorem mean_of_above (hP : FieldLaw P) (inv : Invariant P)
    (h₂ : ∀ f : Test, MemLp (fun X => X f) 2 P.toMeasure)
    (ord : Below Q P) {m : ℝ} (hm : 0 < m) (hq : HasMean Q m) :
    ∃ M : ℝ, m ≤ M ∧ HasMean P M := by
  obtain ⟨L,hL⟩ := linear_expectation hP h₂
  have hi (f : Test) := (h₂ f).integrable (by norm_num)
  have lower (f : Test) (hf : ∀ x, 0 ≤ f x) : m * (∫ x, f x) ≤ L f := by
    rw [hL, ← (hq f).2]
    exact integral_le ord hf (hq f).1 (hi f)
  have pos (f : Test) (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f :=
    (mul_nonneg hm.le (integral_nonneg hf)).trans (lower f hf)
  have hinv (z : Space) (f : Test) : L (translateTest z f) = L f := by
    have he := integral_map (μ := P.toMeasure) (measurable_translateField z).aemeasurable
      (measurable_pi_apply f).aestronglyMeasurable
    rw [← ProbabilityMeasure.toMeasure_map, inv z] at he
    rw [hL, hL]
    exact he.symm
  let g := Tests.unitBump 0 1 one_pos
  have hg : UnitSmear g := Tests.unitSmear_unitBump 0 1 one_pos
  refine ⟨L g, ?_, fun f => ⟨hi f, ?_⟩⟩
  · simpa only [hg.2, mul_one] using lower g hg.1
  · rw [← hL]
    simpa only [hg.2, mul_one] using proportional pos hinv f g

private theorem neg_mean {m : ℝ} (h : HasMean P m) : HasMean (P.map Neg.neg) (-m) := by
  intro f
  have hn : Measurable (Neg.neg : Field → Field) := measurable_neg
  have hf : Measurable (fun X : Field => X f) := measurable_pi_apply f
  rw [ProbabilityMeasure.toMeasure_map]
  constructor
  · rw [integrable_map_measure hf.aestronglyMeasurable hn.aemeasurable]
    exact (h f).1.neg
  rw [integral_map hn.aemeasurable hf.aestronglyMeasurable]
  change (∫ X, -(X f) ∂P.toMeasure) = _
  rw [integral_neg, (h f).2, neg_mul]

/-- Fit the support strictly inside a dyadic reference chart. The
fourth moment passes to the reference limit and then to the DLR
state by domination on a slightly smaller open set. -/
theorem smear_memLp {p : Parameters} {K : Specification}
    (mom : Inputs.ChartMoments p) (bounded : BoundedMarkov p K)
    (h0 : p.field = 0) (hp : DLR p K P) (f : Test) :
    MemLp (fun X => X f) 2 P.toMeasure := by
  obtain ⟨s₀,href,_⟩ := bounded.1
  obtain ⟨j,hj,hfit⟩ := ((eventually_ge_atTop s₀).and
    (SmearLimit.chart_eventually Threshold.ref_tendsto f)).exists
  have hidx : s₀ ≤ Threshold.refIndex j := by
    unfold Threshold.refIndex
    have := Nat.lt_two_pow_self (n := j)
    omega
  have hside : side (Threshold.refIndex j) = 2 ^ (j+1) := by
    exact_mod_cast Threshold.ref_side j
  obtain ⟨T,hT⟩ := (href _ hidx ⟨j+1,hside⟩).exists
  obtain ⟨B,hB⟩ := SmearLimit.fourth_of_chart h0 mom hfit
  have h4 := SmearLimit.fourth_limit hT.2 hB
  obtain ⟨U,ho,hf,hc,hk⟩ := exists_open_between_and_isCompact_closure
    f.hasCompactSupport.isCompact Metric.isOpen_ball hfit
  obtain ⟨C,_,hdom⟩ := bounded.2.2.2.1 U ho (hk.isBounded.subset subset_closure)
    _ T ⟨0,hc⟩ hT
  have hle := (hdom P ((bounded.2.2.1 P).mpr hp)).1
  exact (memLp_two_iff_integrable_sq (measurable_pi_apply f).aestronglyMeasurable).mpr
    (h4.of_marginal_le hf hle).second.1

end EndpointMeans

/-- Proposition 8.1, opposite nonzero means of the upper and lower
states below the critical mass at zero field. -/
theorem Endpoints.opposite {p : Parameters} {K : Specification} {lo hi : State}
    (e : Endpoints p K lo hi) (inv : Invariant hi) (flip : lo = hi.map Neg.neg)
    (mom : Inputs.ChartMoments p) (bounded : BoundedMarkov p K)
    (phase : PhaseBoundary p K) (h0 : p.field = 0) (hc : p.mass < criticalMass p) :
    Opposite hi lo := by
  obtain ⟨P,_,hp,_,_,_,_,m,hm,hpm,_⟩ := (phase.2.2.2 h0).2.1 hc
  have h₂ := EndpointMeans.smear_memLp mom bounded h0 e.2.1
  obtain ⟨M,hle,hM⟩ := EndpointMeans.mean_of_above e.2.1.1.1 inv h₂ (e.2.2 P hp).2 hm hpm
  exact ⟨M,hm.trans_le hle,hM,flip.symm ▸ EndpointMeans.neg_mean hM⟩

end QuarticField
end
