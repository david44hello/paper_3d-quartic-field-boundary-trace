-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridTrace
public import QuarticField.Denoise

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.JointPredictor
open GridSurface Denoise

variable {S D K : Set Space} {s d : ℕ} {k : ℝ}

/-- Multiplying the independent site noises by the unnormalized smear
coefficients gives this variance factor, with one power of the mass. -/
def gridVariance (hS : IsCompact S) (s : ℕ) (b : Test) (n : ℕ) : ℝ :=
  ∑ x, masses S s n x * (b (projection n s hS x))^2

def variance (S : Set Space) (b : Test) : ℝ :=
  ∫ x, (b x)^2 ∂surfaceMeasure S

theorem variance_tendsto (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) (b : Test) :
    Tendsto (gridVariance (frontier_compact hD) s b) atTop (𝓝 (variance (frontier D) b)) := by
  let ψ : C(Space, ℝ) := ⟨fun x => (b x)^2, b.continuous.pow 2⟩
  have h := (masses_weak hD hs ψ).2
  simp only [SharpEnergy.atoms_eval] at h
  exact h

/-- Precision is k divided by the variance factor. Use precision one
when a coarse grid has missed the support of a coordinate. -/
def gridWeight (hS : IsCompact S) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (hk : 0 < k) (n : ℕ) : Weight d :=
  ⟨fun i => if 0 < gridVariance hS s (f (j i)) n then
    k / gridVariance hS s (f (j i)) n else 1,
    fun i => by dsimp only; split <;> positivity⟩

def traceWeight (S : Set Space) (f : ℕ → Test) (j : Fin d → ℕ)
    (hk : 0 < k) (hpos : ∀ i, 0 < variance S (f (j i))) : Weight d :=
  ⟨fun i => k / variance S (f (j i)), fun i => div_pos hk (hpos i)⟩

theorem gridWeight_eventually (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (f : ℕ → Test) (j : Fin d → ℕ) (hk : 0 < k)
    (hpos : ∀ i, 0 < variance (frontier D) (f (j i))) :
    ∀ᶠ n in atTop, ∀ i, 0 < gridVariance (frontier_compact hD) s (f (j i)) n ∧
      (gridWeight (frontier_compact hD) s f j hk n).val i =
        k / gridVariance (frontier_compact hD) s (f (j i)) n := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(variance_tendsto hD hs (f (j i))).eventually (lt_mem_nhds (hpos i))] with n hn
  exact ⟨hn, ite_eq_left hn⟩

theorem precision_tendsto (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (f : ℕ → Test) (j : Fin d → ℕ) (hk : 0 < k)
    (hpos : ∀ i, 0 < variance (frontier D) (f (j i))) (i : Fin d) :
    Tendsto (fun n => (gridWeight (frontier_compact hD) s f j hk n).val i) atTop
      (𝓝 (k / variance (frontier D) (f (j i)))) := by
  refine ((tendsto_const_nhds (x := k)).div
    (variance_tendsto hD hs (f (j i))) (hpos i).ne').congr' ?_
  filter_upwards [gridWeight_eventually hD hs f j hk hpos] with n hn
  exact (hn i).2.symm

theorem gridWeight_tendsto (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (f : ℕ → Test) (j : Fin d → ℕ) (hk : 0 < k)
    (hpos : ∀ i, 0 < variance (frontier D) (f (j i))) :
    Tendsto (gridWeight (frontier_compact hD) s f j hk) atTop
      (𝓝 (traceWeight (frontier D) f j hk hpos)) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr (precision_tendsto hD hs f j hk hpos))

/-- The diagonal coefficient obtained by summing the site noise variances.
Zero mass gives zero contribution on both sides. -/
theorem noise_variance (hS : IsCompact S) (s : ℕ) (b : Test) (n : ℕ) (hk : 0 < k) :
    (∑ x, (smears hS s b n x)^2 / (k * masses S s n x)) =
      gridVariance hS s b n / k := by
  rw [gridVariance, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : masses S s n x = 0
  · simp [smears, hx]
  rw [smears]
  field_simp

/-- For disjoint bumps the whole matrix of weighted site-noise products
is diagonal and its entries are reciprocal precisions. -/
theorem noise_diagonal (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (f : ℕ → Test) (j : Fin d → ℕ) (hk : 0 < k)
    (hpos : ∀ i, 0 < variance (frontier D) (f (j i)))
    (disj : ∀ i l, i ≠ l → ∀ y ∈ frontier D, f (j i) y * f (j l) y = 0) :
    let hS := frontier_compact hD
    ∀ᶠ n in atTop, ∀ i l,
      (∑ x, smears hS s (f (j i)) n x * smears hS s (f (j l)) n x /
        (k * masses (frontier D) s n x)) =
      if i = l then ((gridWeight hS s f j hk n).val i)⁻¹ else 0 := by
  intro hS
  filter_upwards [gridWeight_eventually hD hs f j hk hpos] with n hn
  intro i l
  by_cases hil : i = l
  · subst l
    rw [ite_eq_left rfl, (hn i).2, inv_div]
    simpa only [sq] using noise_variance hS s (f (j i)) n hk
  rw [ite_eq_right hil]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ active n s (frontier D)
  · rw [smears, smears, mul_mul_mul_comm, disj i l hil _ (projection_spec hS hx).1,
      mul_zero, zero_div]
  · simp [smears, masses_inactive hx]

variable {family : Set State} {γ : TraceMap} {p : Parameters} {Q T : State}
  {f : ℕ → Test} {F : Field → ℝ}

/-- No normalization by patch area is made in these coordinates. -/
def gridVector (hS : IsCompact S) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (n : ℕ) (φ : Torus n s → ℝ) : Vec d :=
  fun i => Infrared.smear (smears hS s (f (j i)) n) φ

theorem gridVector_measurable (hS : IsCompact S) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (n : ℕ) : Measurable (gridVector hS s f j n) := by
  unfold gridVector Infrared.smear
  fun_prop

def gridLaw (hS : IsCompact S) (p : Parameters) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (hf : ContinuousObservable F) (n : ℕ) : Law d := by
  have hm := (hf.1.comp (measurable_torusField n s)).prodMk (gridVector_measurable hS s f j n)
  exact (periodic p n s).map (fun φ => (F (torusField n s φ), gridVector hS s f j n φ))

def traceLaw (T : State) (hγ : Measurable γ) (j : Fin d → ℕ)
    (hf : ContinuousObservable F) : Law d := by
  have hm : Measurable (fun X => (F X, fun i => γ X (j i))) :=
    hf.1.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ)
  exact T.map (fun X => (F X, fun i => γ X (j i)))

theorem gridLaw_integral (hS : IsCompact S) (p : Parameters) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (hf : ContinuousObservable F) (n : ℕ)
    {g : ℝ × Vec d → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂(gridLaw hS p s f j hf n).toMeasure) =
      ∫ φ, g (F (torusField n s φ), gridVector hS s f j n φ) ∂(periodic p n s).toMeasure := by
  have hm : Measurable (fun φ => (F (torusField n s φ), gridVector hS s f j n φ)) :=
    (hf.1.comp (measurable_torusField n s)).prodMk (gridVector_measurable hS s f j n)
  rw [gridLaw, ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
    hg.aestronglyMeasurable]

theorem traceLaw_integral (T : State) (hγ : Measurable γ) (j : Fin d → ℕ)
    (hf : ContinuousObservable F) {g : ℝ × Vec d → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂(traceLaw T hγ j hf).toMeasure) =
      ∫ X, g (F X, fun i => γ X (j i)) ∂T.toMeasure := by
  have hm : Measurable (fun X => (F X, fun i => γ X (j i))) :=
    hf.1.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ)
  rw [traceLaw, ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
    hg.aestronglyMeasurable]

/-- Weak convergence of the joint laws on the Euclidean observation space.
Boundedness of F gives one compact interval for its possible values, so a
continuous joint test has a uniform modulus on each vector ball. -/
theorem law_tendsto (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hK : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (j : Fin d → ℕ) (hf : ContinuousObservable F) :
    Tendsto (gridLaw (frontier_compact hD) p s f j hf) atTop (𝓝 (traceLaw T hγ j hf)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp only [gridLaw_integral _ _ _ _ _ _ _ g.continuous.measurable,
    traceLaw_integral _ _ _ _ g.continuous.measurable]
  refine GridSurface.joint carry hγ hD hT heat hK hs room small dom spin bump hq ht j
    (H := fun X z => g (F X,z)) ⟨?_, ⟨‖g‖, fun X z => ?_⟩, ?_⟩ ?_
  · exact g.continuous.measurable.comp ((hf.1.comp measurable_fst).prodMk measurable_snd)
  · simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (F X,z)
  · intro X Y z w hx hy hxy hz
    exact (g.continuous.tendsto _).comp ((hf.2.2 X Y hx hy hxy).prodMk_nhds hz)
  · intro R ε hε
    obtain ⟨B,hB⟩ := hf.2.1
    have hc := (isCompact_Icc (a := -B) (b := B)).prod (isCompact_closedBall (0 : Vec d) R)
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hc.uniformContinuousOn_of_continuous g.continuous.continuousOn) ε hε
    refine ⟨δ,hδ,fun X z w hz hw hd => ?_⟩
    rw [← Real.dist_eq]
    refine h (F X,z) ⟨abs_le.mp (hB X), mem_closedBall_zero_iff.mpr hz⟩
      (F X,w) ⟨abs_le.mp (hB X), mem_closedBall_zero_iff.mpr hw⟩ ?_
    rw [Prod.dist_eq]
    exact max_le (by simpa using hδ.le) hd

def gridParam (hS : IsCompact S) (p : Parameters) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (hf : ContinuousObservable F) (hk : 0 < k) (n : ℕ) : Param d :=
  (gridLaw hS p s f j hf n, gridWeight hS s f j hk n)

def traceParam (S : Set Space) (T : State) (hγ : Measurable γ) (f : ℕ → Test)
    (j : Fin d → ℕ) (hf : ContinuousObservable F) (hk : 0 < k)
    (hpos : ∀ i, 0 < variance S (f (j i))) : Param d :=
  (traceLaw T hγ j hf, traceWeight S f j hk hpos)

/-- The actual laws and positive diagonal precisions converge together.
The trace witness and the list of test indices are fixed across meshes. -/
theorem param_tendsto (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hK : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (j : Fin d → ℕ) (hf : ContinuousObservable F)
    (hk : 0 < k) (hpos : ∀ i, 0 < variance (frontier D) (f (j i))) :
    Tendsto (gridParam (frontier_compact hD) p s f j hf hk) atTop
      (𝓝 (traceParam (frontier D) T hγ f j hf hk hpos)) :=
  (law_tendsto carry hγ hD hT heat hK hs room small dom spin bump hq ht j hf).prodMk_nhds
    (gridWeight_tendsto hD (room.trans (interior_subset.trans hs)) f j hk hpos)

/-- With a bound for F the clipping in the posterior leaves the first
coordinate unchanged under both of the joint laws. -/
theorem law_bounds (hS : IsCompact S) (p : Parameters) (s : ℕ) (f : ℕ → Test)
    (T : State) (hγ : Measurable γ) (j : Fin d → ℕ) (hf : ContinuousObservable F)
    {B : ℝ} (hb : ∀ X, |F X| ≤ B) :
    (∀ n, ∀ᵐ x ∂(gridLaw hS p s f j hf n).toMeasure, |x.1| ≤ B) ∧
    ∀ᵐ x ∂(traceLaw T hγ j hf).toMeasure, |x.1| ≤ B := by
  have hs : MeasurableSet {x : ℝ × Vec d | |x.1| ≤ B} :=
    measurableSet_le measurable_fst.abs measurable_const
  constructor
  · intro n
    have hm : Measurable (fun φ => (F (torusField n s φ), gridVector hS s f j n φ)) :=
      (hf.1.comp (measurable_torusField n s)).prodMk (gridVector_measurable hS s f j n)
    rw [gridLaw, ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable hs]
    exact ae_of_all _ fun φ => hb (torusField n s φ)
  · have hm : Measurable (fun X => (F X, fun i => γ X (j i))) :=
      hf.1.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ)
    rw [traceLaw, ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable hs]
    exact ae_of_all _ hb

/-- Local uniform convergence of the four predictor functions and the
mean-square replacement on the original periodic spin spaces. -/
theorem predictor_limits (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hK : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (j : Fin d → ℕ) (hf : ContinuousObservable F)
    (hk : 0 < k) (hpos : ∀ i, 0 < variance (frontier D) (f (j i)))
    {B : ℝ} (hb : ∀ X, |F X| ≤ B) :
    let P := gridParam (frontier_compact hD) p s f j hf hk
    let q := traceParam (frontier D) T hγ f j hf hk hpos
    let Z := gridVector (frontier_compact hD) s f j
    TendstoLocallyUniformly (fun n => numer B (P n)) (numer B q) atTop ∧
    TendstoLocallyUniformly (fun n => denom (P n)) (denom q) atTop ∧
    TendstoLocallyUniformly (fun n => posterior B (P n)) (posterior B q) atTop ∧
    TendstoLocallyUniformly (fun n => predictor B (P n)) (predictor B q) atTop ∧
    Tendsto (fun n => ∫ φ, (predictor B (P n) (Z n φ) - predictor B q (Z n φ))^2
      ∂(periodic p n s).toMeasure) atTop (𝓝 0) := by
  intro P q Z
  have hB := (abs_nonneg _).trans (hb 0)
  have hl := law_tendsto carry hγ hD hT heat hK hs room small dom spin bump hq ht j hf
  obtain ⟨hn,hd,hr,ha,he⟩ := Denoise.limits hB hl
    (w := gridWeight (frontier_compact hD) s f j hk)
    (v := traceWeight (frontier D) f j hk hpos)
    (precision_tendsto hD (room.trans (interior_subset.trans hs)) f j hk hpos)
  refine ⟨hn,hd,hr,ha,he.congr' (Eventually.of_forall fun n => ?_)⟩
  have hc (a : Param d) : Continuous (fun x : ℝ × Vec d => predictor B a x.2) :=
    (predictor_cont hB).comp ((continuous_const (y := a)).prodMk continuous_snd)
  exact gridLaw_integral (frontier_compact hD) p s f j hf n
    (g := fun x => (predictor B (P n) x.2 - predictor B q x.2)^2)
    (((hc (P n)).sub (hc q)).pow 2).measurable

/-- Compact containment of the actual lattice vectors follows by projection
of the convergent joint laws, including the initial coarse meshes. -/
theorem gridVector_tight (hS : IsCompact S) (p : Parameters) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (hf : ContinuousObservable F) {ν : Law d}
    (hl : Tendsto (gridLaw hS p s f j hf) atTop (𝓝 ν)) (ε : ℝ) (he : 0 < ε) :
    ∃ L : Set (Vec d), IsCompact L ∧ ∀ n,
      (periodic p n s).toMeasure.real (gridVector hS s f j n ⁻¹' Lᶜ) ≤ ε := by
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (gridLaw hS p s f j hf) ν hl continuous_snd
  obtain ⟨L,hL,hc⟩ := ProductTight.compact_of_tendsto hm (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr he)
  refine ⟨L,hL,fun n => ?_⟩
  have hb := hc n
  have hmap : Measurable (fun φ => (F (torusField n s φ), gridVector hS s f j n φ)) :=
    (hf.1.comp (measurable_torusField n s)).prodMk (gridVector_measurable hS s f j n)
  rw [ProbabilityMeasure.toMeasure_map, gridLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd hmap,
    Measure.map_apply (measurable_snd.comp hmap) hL.isClosed.measurableSet.compl] at hb
  exact ENNReal.toReal_le_of_le_ofReal he.le hb

end QuarticField.JointPredictor
end
