-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FinitePrediction
public import QuarticField.JointPredictor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Prediction
open JointPredictor Denoise

variable {p : Parameters} {D : Domain} {s : ℕ} {f : ℕ → Test} {F : Field → ℝ}
  {family : Set State} {γ : TraceMap} {T Q : State} {K : Set Space}

/-- At each accuracy choose the precision scale and the finite list once,
before refining the grid. The predictor itself uses the current mesh law. -/
def PredictionRisk (p : Parameters) (D : Domain) (s : ℕ) (f : ℕ → Test)
    {F : Field → ℝ} (hf : ContinuousObservable F) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (k : ℝ) (hk : 0 < k) (d : ℕ) (j : Fin d → ℕ),
    (∀ i, 0 < variance (frontier D.val) (f (j i))) ∧
    ∀ᶠ n in atTop, (∫ φ, (layer p D F n (torusField n s φ) -
      predictor 1 (gridParam (frontier_compact D) p s f j hf hk n)
        (gridVector (frontier_compact D) s f j n φ))^2 ∂(periodic p n s).toMeasure) ≤ δ

private def clipUnit (x : ℝ) : ℝ := max (min x 1) 0

private theorem clipUnit_mem (x : ℝ) : clipUnit x ∈ Icc 0 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

private theorem clipUnit_error {x : ℝ} (hx : x ∈ Icc 0 1) (y : ℝ) :
    |x - clipUnit y| ≤ |x - y| := by
  have he : clipUnit x = x := by rw [clipUnit, min_eq_left hx.2, max_eq_left hx.1]
  calc
    _ = |clipUnit x - clipUnit y| := by rw [he]
    _ ≤ |min x 1 - min y 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

section Error
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem mean_abs_of_sq {u : Ω → ℝ} (hu : Measurable u) (hb : ∀ x, |u x| ≤ 2)
    {η : ℝ} (hη : 0 < η) (h : (∫ x, (u x)^2 ∂μ) ≤ η^2) :
    Integrable (fun x => |u x|) μ ∧ (∫ x, |u x| ∂μ) ≤ η := by
  have hi : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable 2
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hi2 : Integrable (fun x => |u x|^2) μ := by
    refine Integrable.of_bound (by fun_prop) (2^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _) hi.abs hi2
  simp only [sq_abs] at hj
  refine ⟨hi.abs, ?_⟩
  nlinarith only [hj, h, hη]

/-- Both errors are measured on the same probability space. Projection
onto the unit interval does not increase distance to the target. -/
private theorem risk_to_gap {X Y Z : Ω → ℝ}
    (hx : Measurable X) (bx : ∀ x, X x ∈ Icc 0 1)
    (hy : Measurable Y) (by' : ∀ x, |Y x| ≤ 1)
    (hz : Measurable Z) (bz : ∀ x, |Z x| ≤ 1)
    {ε : ℝ} (he : 0 < ε)
    (hxy : (∫ x, (X x - Y x)^2 ∂μ) ≤ (ε/2)^2)
    (hyz : (∫ x, (Y x - Z x)^2 ∂μ) ≤ (ε/2)^2) :
    (∫ x, |X x - clipUnit (Z x)| ∂μ) ≤ ε := by
  have bxy (x) : |X x - Y x| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (bx x).1]
    linarith only [(bx x).2, by' x]
  have byz (x) : |Y x - Z x| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [by' x, bz x])
  obtain ⟨i1,h1⟩ := mean_abs_of_sq (hx.sub hy) bxy (half_pos he) hxy
  obtain ⟨i2,h2⟩ := mean_abs_of_sq (hy.sub hz) byz (half_pos he) hyz
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (i1.add i2)
    (ae_of_all _ fun x => (clipUnit_error (bx x) (Z x)).trans (abs_sub_le _ (Y x) _))).trans ?_
  rw [integral_add' i1 i2]
  exact (add_le_add h1 h2).trans_eq (add_halves ε)

end Error

/-- The mesh-dependent predictor can be replaced by one continuous function
of the finite list, independent of the mesh and valued in the unit interval. -/
theorem finite_of_risk (carry : CommonTrace.Carries D.val family f γ)
    (hγ : Measurable γ) (hT : T ∈ family) (heat : Heat.LineEstimate)
    (hK : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (hf : ContinuousObservable F) (hu : unit F)
    (risk : PredictionRisk p D s f hf) : FiniteApprox p D s f F := by
  intro ε he
  have hδ : 0 < (ε/2)^2 := by positivity
  obtain ⟨k,hk,d,j,hpos,hr⟩ := risk _ hδ
  let P := gridParam (frontier_compact D) p s f j hf hk
  let q := traceParam (frontier D.val) T hγ f j hf hk hpos
  let Z := gridVector (frontier_compact D) s f j
  have lim : Tendsto (fun n => ∫ φ, (predictor 1 (P n) (Z n φ) - predictor 1 q (Z n φ))^2
      ∂(periodic p n s).toMeasure) atTop (𝓝 0) :=
    (predictor_limits carry hγ D.property hT heat hK hs room small dom spin bump hq ht
      j hf hk hpos hu.norm).2.2.2.2
  have hc (a : Param d) : Continuous (predictor 1 a) :=
    (predictor_cont zero_le_one).comp ((continuous_const (y := a)).prodMk continuous_id)
  refine ⟨d,j,fun z => clipUnit (predictor 1 q z), ?_, fun _ => clipUnit_mem _, ?_⟩
  · exact (show Continuous clipUnit by unfold clipUnit; fun_prop).comp (hc q)
  filter_upwards [hr,lim.eventually_lt_const hδ] with n hn he'
  have hL : unit (layer p D F n) := mean_unit p n (core D n) hu
  have hm : Measurable (Z n) := gridVector_measurable _ _ _ _ _
  exact risk_to_gap (hL.1.comp (measurable_torusField n s)) (fun φ => hL.2 (torusField n s φ))
    ((hc (P n)).measurable.comp hm) (fun φ => predictor_le zero_le_one (P n) (Z n φ))
    ((hc q).measurable.comp hm) (fun φ => predictor_le zero_le_one q (Z n φ)) he hn he'.le

/-- The squared-risk input restricted to the interior ramps used in
the construction of the conditional law. -/
def RiskEstimates (p : Parameters) (D : Domain) (s : ℕ) (f : ℕ → Test) : Prop :=
  ∀ {d : ℕ} (b : Fin d → Test) (a : Fin d → ℝ) (r : ℕ)
    (hb : ∀ i, Orthants.Positive D.val (b i)),
    PredictionRisk p D s f (Ramp.admissible_cylinder (fun i => (hb i).2) a r).observable

theorem finite_estimates_of_risk (carry : CommonTrace.Carries D.val family f γ)
    (hγ : Measurable γ) (hT : T ∈ family) (heat : Heat.LineEstimate)
    (hK : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (risk : RiskEstimates p D s f) : FiniteEstimates p D s f := by
  intro d b a r hb
  exact finite_of_risk carry hγ hT heat hK hs room small dom spin bump hq ht
    (Ramp.admissible_cylinder (fun i => (hb i).2) a r).observable
    (ExteriorTests.Test01.ramp hb a r).basic (risk b a r hb)

end QuarticField.Prediction
end
