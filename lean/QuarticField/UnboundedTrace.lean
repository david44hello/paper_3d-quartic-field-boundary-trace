-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BoundedTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField

namespace UnboundedTrace
open CommonTrace SurfaceGrowth SharpEnergy Threshold

variable {D S K U : Set Space} {p : Parameters} {f : Test} {g : ℕ → Test}

/-- A compact part of a regular frontier has a uniform quadratic area
bound. The defining functions only need to exist near this part. -/
theorem compact_growth (hD : Regular D) (hS : IsCompact S) (hs : S ⊆ frontier D) :
    AreaBound S := by
  have bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (S ∩ frontier D ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2) := by
    refine hS.induction_on (p := fun s => ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
      area (s ∩ frontier D ∩ Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2)) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun x r _ => by simp [area]⟩
    · rintro s t hst ⟨A, hA, h⟩
      exact ⟨A, hA, fun x r hr => (area_mono (by gcongr)).trans (h x r hr)⟩
    · rintro s t ⟨A,hA,h⟩ ⟨B,hB,h'⟩
      refine ⟨A+B, add_nonneg hA hB, fun x r hr => ?_⟩
      rw [union_inter_distrib_right, union_inter_distrib_right, add_mul,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (area_union _ _).trans (add_le_add (h x r hr) (h' x r hr))
    · intro x hx
      obtain ⟨N,hN,i,C,hC,h⟩ := local_chart hD (hs hx)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, chart_area hC h⟩
  rw [inter_eq_self_of_subset_left hs] at bound
  obtain ⟨A,hA,h⟩ := bound
  refine ⟨Real.pi / 4 * A, by positivity, fun x r _ hr => ?_⟩
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 3) => (fun i => v i : Space)) := by
    fun_prop
  have hB : MeasurableSet (Metric.ball x r ∩ S) :=
    measurableSet_ball.inter hS.isClosed.measurableSet
  rw [surfaceMeasure, Measure.restrict_apply measurableSet_ball, smul_apply,
    Measure.map_apply hm hB, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity),
    inter_comm]
  exact mul_le_mul_right (h x r hr) _

/-- Restricting surface measure to the support of the test preserves every
tested moment, even for a noncompact surface. -/
theorem restrict_integral (S : Set Space) (f : Test) (ψ : Space → ℝ) :
    (∫ x, ψ x * f x ∂surfaceMeasure (tsupport f ∩ S)) =
      ∫ x, ψ x * f x ∂surfaceMeasure S := by
  have he : surfaceMeasure (tsupport f ∩ S) = (surfaceMeasure S).restrict (tsupport f) := by
    unfold surfaceMeasure
    rw [Measure.restrict_restrict (isClosed_tsupport _).measurableSet]
  rw [he]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  exact ae_of_all _ fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Only the part of the surface on the support of f enters the definition
of a one-sided approximation. This also compares different completions. -/
theorem approximates_congr {S' : Set Space}
    (he : tsupport f ∩ S = tsupport f ∩ S') :
    Approximates U S f g ↔ Approximates U S' f g := by
  have eq (ψ : Space → ℝ) : (∫ x, ψ x * f x ∂surfaceMeasure S) =
      ∫ x, ψ x * f x ∂surfaceMeasure S' := by
    rw [← restrict_integral S f ψ, he, restrict_integral]
  unfold Approximates
  simp_rw [he, eq]

/-- In particular one may cut the surface by a closed ball containing
the support without changing the admissible sequences. -/
theorem approximates_cut (hK : tsupport f ⊆ K) :
    Approximates U (K ∩ S) f g ↔ Approximates U S f g :=
  approximates_congr (by rw [← inter_assoc, inter_eq_self_of_subset_left hK])

/-- One-sided approximations on any regular domain. The only compactness
used here is that of the support of a single test. -/
theorem approximates (hD : Regular D) (f : Test) (U : Set Space)
    (hu : U = D ∨ U = exterior D) :
    ∃ g : ℕ → Test, Approximates U (frontier D) f g := by
  let S := tsupport f ∩ frontier D
  have hc : IsCompact S := f.hasCompactSupport.isCompact.inter_right isClosed_frontier
  have hs : S ⊆ frontier D := inter_subset_right
  obtain ⟨A,hA,hg⟩ := compact_growth hD hc hs
  have hk : IsCompact (tsupport f ∩ S) := f.hasCompactSupport.isCompact.inter_right hc.isClosed
  obtain ⟨g,hg'⟩ := SmoothSide.approximates_exists (f := f) hc.isClosed hA hg
    (SideBalls.side_balls hD hk (inter_subset_right.trans hs) hu)
  exact ⟨g, (approximates_cut (f := f) (K := tsupport f) Subset.rfl).mp hg'⟩

/-- For a single compactly supported test one chart is enough for every
locally normal law. Q is its zero-field reference, with a local energy
estimate. The open ball W contains the entire test support. -/
theorem local_reference (h : PhaseInputs p) (heat : Heat.LineEstimate) (f : Test) :
    ∃ (K W : Set Space) (Q : State), IsCompact K ∧ IsOpen W ∧ tsupport f ⊆ W ∧
      W ⊆ interior K ∧ FieldLaw Q ∧ Energy Q K ∧
      ∀ P : State, LocallyNormal p P → marginal P W ≪ marginal Q W := by
  obtain ⟨r,hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space)
  let W := Metric.ball (0 : Space) (r+1)
  let K := Metric.closedBall (0 : Space) (r+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have ho : IsOpen W := Metric.isOpen_ball
  have hb : Bornology.IsBounded W := Metric.isBounded_ball
  obtain ⟨j,⟨Q,T,hq,ht,he⟩,hs⟩ := ((ReferencePair.reference_tilt h.bound h.chart h.modes).and
    (ref_tendsto.eventually (eventually_gt_atTop (4*(r+1))))).exists
  have hc : K ⊆ QuarticField.chart (refIndex j) :=
    Metric.closedBall_subset_ball (by linarith)
  have small (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      dist x y < (side (refIndex j) : ℝ)/2 := by
    linarith only [hs, Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy,
      dist_triangle_right x y (0 : Space)]
  have enc : Encloses W (refIndex j) :=
    ⟨0, Metric.closure_ball_subset_closedBall.trans hc⟩
  have en : Energy Q K := Infrared.smooth_energy (Heat.sampling heat hk hc small)
    hk (h.gaussian p.mass) h.pair h.chart hq
  refine ⟨K,W,Q,hk,ho,hr.trans (Metric.closedBall_subset_ball (lt_add_one _)),
    Metric.ball_subset_interior_closedBall,hq.2.1,en,?_⟩
  intro P hp
  have hd := uniform_densities h.spin h.comparison
  have hex := ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison
  have hac : T.toMeasure ≪ Q.toMeasure := by
    rw [he]
    exact tilted_absolutelyContinuous _ _
  exact ((hd.normal_iff hex ho hb enc ht).mp (hp.2 W ho hb)).trans
    (hac.map (measurable_observe W))

/-- Restricting to a subsequence leaves a one-sided approximation. -/
theorem subseq (hg : Approximates U S f g) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Approximates U S f (g ∘ a) := by
  obtain ⟨hu,hn,⟨L,hL,hl⟩,⟨C,hC⟩,ht⟩ := hg
  exact ⟨fun n => hu (a n), fun W ho hs => ha.eventually (hn W ho hs),
    ⟨L,hL,fun n => hl (a n)⟩, ⟨C,fun n => hC (a n)⟩, fun ψ hc => (ht ψ hc).comp ha⟩

/-- One sequence chosen using the local zero-field reference. Its upper
limit is a simultaneous version of the surface smear for every locally
normal law and every one-sided approximation of that test. -/
theorem coordinate (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hD : Regular D) (f : Test) :
    ∃ k : ℕ → Test, Approximates D (frontier D) f k ∧
      ∀ U g, Approximates U (frontier D) f g → ∀ P, LocallyNormal p P →
        TendstoInMeasure P.toMeasure (fun n X => X (g n)) atTop
          (fun X => limsup (fun n => X (k n)) atTop) := by
  obtain ⟨K,W,Q,hk,ho,hf,hw,hq,⟨C,B,hC,_,G,hG,second⟩,hac⟩ := local_reference h heat f
  have hfw : tsupport f ∩ frontier D ⊆ W := inter_subset_left.trans hf
  obtain ⟨Y,_,hlim⟩ := trace_exists hq hk (hfw.trans hw) hC hG second
  obtain ⟨g,hg⟩ := approximates hD f D (Or.inl rfl)
  obtain ⟨a,ha,hl⟩ := (hlim D g hg).2.exists_seq_tendsto_ae
  have hka := subseq hg ha.tendsto_atTop
  have he : Y =ᵐ[Q.toMeasure] fun X => limsup (fun n => X ((g ∘ a) n)) atTop := by
    filter_upwards [hl] with X hX
    exact hX.limsup_eq.symm
  refine ⟨g ∘ a,hka,fun U v hv P hP => ?_⟩
  exact measure_transfer (hka.2.1 W ho hfw) (hv.2.1 W ho hfw) (hac P hP)
    ((hlim U v hv).2.congr_right he)

/-- Assemble any dense family using a separate bounded reference chart
per coordinate. A single measurable map serves all locally normal laws.
It factors pointwise through restriction to every open neighborhood of
the frontier and is readable almost surely from either open side. -/
theorem common (h : PhaseInputs p) (heat : Heat.LineEstimate) (hD : Regular D)
    {tests : ℕ → Test} (dense : DenseOnSurface (frontier D) tests) :
    ∃ γ : TraceMap, SharpTrace D {P | LocallyNormal p P} γ ∧
      Carries D {P | LocallyNormal p P} tests γ ∧
      ∀ W, IsOpen W → frontier D ⊆ W →
        ∃ F : Inside W → Trace, Measurable F ∧ γ = F ∘ observe W := by
  choose k hk hlim using fun i => coordinate h heat hD (tests i)
  have side (P : State) (hp : LocallyNormal p P) (U : Set Space)
      (hu : U = D ∨ U = exterior D) : ReadFrom P U (tailTrace k) := by
    apply readFrom_of_tests
    intro i
    obtain ⟨g,hg⟩ := approximates hD (tests i) U hu
    exact ⟨g,hg.1,hlim i U g hg P hp⟩
  have carry : Carries D {P | LocallyNormal p P} tests (tailTrace k) :=
    fun i U _ g hg P hp => hlim i U g hg P hp
  refine ⟨tailTrace k, ⟨measurable_tailTrace k, fun P hp =>
    ⟨side P hp D (Or.inl rfl), side P hp (exterior D) (Or.inr rfl)⟩,
    tests,dense,fun i U hu => ⟨approximates hD (tests i) U hu, carry i U hu⟩⟩,
    carry,fun W ho hs => ?_⟩
  have hloc (i) : ∀ᶠ n in atTop, k i n ∈ regionTests W :=
    (hk i).2.1 W ho (inter_subset_right.trans hs)
  exact ⟨localTrace W k,measurable_localTrace W k,(localTrace_observe hloc).symm⟩

/-- Two traces, possibly constructed with different reference charts or
different countable families, agree on a shared test wherever their
frontiers coincide on its support. The open sides need not agree. -/
theorem agree_on_patch (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hD : Regular D) {E : Set Space} (hE : Regular E) {P : State} (hp : LocallyNormal p P)
    {family family' : Set State} (hP : P ∈ family) (hP' : P ∈ family')
    {u v : ℕ → Test} {γ δ : TraceMap}
    (hγ : Carries D family u γ) (hδ : Carries E family' v δ)
    {i j : ℕ} (ht : u i = v j)
    (hs : tsupport (u i) ∩ frontier D = tsupport (u i) ∩ frontier E) :
    (fun X => γ X i) =ᵐ[P.toMeasure] fun X => δ X j := by
  obtain ⟨k,_,hl⟩ := coordinate h heat hD (u i)
  obtain ⟨a,ha⟩ := approximates hD (u i) D (Or.inl rfl)
  obtain ⟨b,hb⟩ := approximates hE (v j) E (Or.inl rfl)
  have hb' : Approximates E (frontier D) (u i) b := by
    apply (approximates_congr hs).mpr
    rwa [ht]
  have h₁ := tendstoInMeasure_ae_unique (hγ i D (Or.inl rfl) a ha P hP) (hl D a ha P hp)
  have h₂ := tendstoInMeasure_ae_unique (hδ j E (Or.inl rfl) b hb P hP') (hl E b hb' P hp)
  exact h₁.trans h₂.symm

end UnboundedTrace

namespace PhaseInputs

variable {p : Parameters} {D : Set Space} {P : State}

/-- The trace part of Section 9 on a general regular open set. No
bounded completion of the domain is used. -/
theorem unbounded_trace (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hD : Regular D) (hp : LocallyNormal p P) :
    ∃ γ : TraceMap, SharpTrace D {P} γ := by
  obtain ⟨_,hd⟩ := Tests.dense (frontier D)
  obtain ⟨γ,hγ,_⟩ := UnboundedTrace.common h heat hD hd
  exact ⟨γ, CommonTrace.sharpTrace_mono (singleton_subset_iff.mpr hp) hγ⟩

end PhaseInputs
end QuarticField
end
