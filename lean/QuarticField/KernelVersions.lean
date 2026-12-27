-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CommonTrace

/-!
# Versions of the interior kernel in Theorem 1.1

For an individual state, `Transition.conditional_unique_event` compares arbitrary
Markov kernels. For simultaneous comparison use `Transition.conditional_unique_ae`
or `Transition.conditional_unique_code`.

For the specification, `KernelVersions.of_bounded` supplies a cutoff and a
`KernelVersions.Context`. Its `versions_eq` gives one measurable exceptional
set for each domain and pair of versions, and `null_change` permits arbitrary
Markov extensions there. The original specification provides an everywhere
supported representative. The extensions only satisfy the support requirement
almost everywhere, so `validFor` is kept for the original representative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Classical
namespace QuarticField

namespace Coordinates

variable {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y] {μ : Measure A}

/-- The two kernels may fail to be recovered on different null sets.
Only the encoded laws need a countably generated outcome space. -/
theorem ae_kernel_eq_of_ae_recover [IsFiniteMeasure μ]
    {K L : Kernel A Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (enc : Y → Code) (dec : Code → Y) (he : Measurable enc) (hd : Measurable dec)
    (hK : K.map (dec ∘ enc) =ᵐ[μ] K) (hL : L.map (dec ∘ enc) =ᵐ[μ] L)
    (h : ∀ s : Set Y, MeasurableSet s → ∀ᵐ x ∂μ, K x s = L x s) :
    K =ᵐ[μ] L := by
  have e : K.map enc =ᵐ[μ] L.map enc := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro s u hs hu
    rw [Measure.compProd_apply_prod hs hu, Measure.compProd_apply_prod hs hu]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (h _ (he hu))] with x hx
    rw [Kernel.map_apply' _ he _ hu, Kernel.map_apply' _ he _ hu]
    exact hx
  refine hK.symm.trans (EventuallyEq.trans ?_ hL)
  rw [Kernel.map_comp_right K he hd, Kernel.map_comp_right L he hd]
  filter_upwards [e] with x hx
  rw [Kernel.map_apply _ hd, Kernel.map_apply _ hd, hx]

/-- Recover each genuine row separately. No measurable choice of lifts is needed. -/
theorem map_recover_ae {J : Type} (t : J → Test) {K : Kernel A (J → ℝ)}
    {enc : (J → ℝ) → Code} {dec : Code → J → ℝ}
    (he : Measurable enc) (hd : Measurable dec)
    (h : ∀ X : SobolevField, dec (enc (fun i => X.val (t i))) = fun i => X.val (t i))
    (hK : ∀ᵐ x ∂μ, ∃ ν : ProbabilityMeasure SobolevField,
      (ν : Measure SobolevField).map (fun X i => X.val (t i)) = K x) :
    K.map (dec ∘ enc) =ᵐ[μ] K := by
  have hm : Measurable (fun (X : SobolevField) i => X.val (t i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp measurable_subtypeVal
  have eq : (dec ∘ enc) ∘ (fun (X : SobolevField) i => X.val (t i)) =
      (fun (X : SobolevField) i => X.val (t i)) := funext h
  filter_upwards [hK] with x hx
  obtain ⟨ν, hν⟩ := hx
  rw [Kernel.map_apply _ (hd.comp he), ← hν, Measure.map_map (hd.comp he) hm, eq]

end Coordinates

/-- True restrictions for almost every trace, with arbitrary exceptional rows. -/
def RestrictionRows (D : Set Space) (μ : Measure Trace) (k : InteriorKernel D) : Prop :=
  ∀ᵐ t ∂μ, ∃ ν : ProbabilityMeasure SobolevField,
    (ν : Measure SobolevField).map (fun X => observe D X.val) = k t

section Conditional
variable {P : State} {D U : Set Space} {γ : TraceMap} {k l : InteriorKernel D}

/-- Changing an interior kernel on a trace-null set preserves every conditional
identity, even when equality of whole rows is not a measurable predicate. -/
theorem conditionalLaw.congr_ae (hk : conditionalLaw P D U γ k) (hγ : Measurable γ)
    (e : k =ᵐ[P.toMeasure.map γ] l) : conditionalLaw P D U γ l := by
  intro s hs
  refine EventuallyEq.trans ?_ (hk s hs)
  filter_upwards [ae_of_ae_map hγ.aemeasurable e] with X hx
  exact congrArg (fun m : Measure (Inside D) => m.real s) hx.symm

theorem resamplingLaw.congr_inside {R : Kernel Field Field}
    (hk : resamplingLaw P D U γ k R) (hγ : Measurable γ)
    (e : k =ᵐ[P.toMeasure.map γ] l) : resamplingLaw P D U γ l R := by
  refine ⟨hk.1, hk.2.1, ?_, hk.2.2.2⟩
  filter_upwards [hk.2.2.1, ae_of_ae_map hγ.aemeasurable e] with X hX hx
  exact hX.trans hx

namespace Transition
variable [IsMarkovKernel k] [IsMarkovKernel l]

/-- For arbitrary versions the exceptional set can depend on the interior event. -/
theorem conditional_unique_event (hγ : Measurable γ)
    (hk : conditionalLaw P D U γ k) (hl : conditionalLaw P D U γ l)
    (s : Set (Inside D)) (hs : MeasurableSet s) :
    ∀ᵐ t ∂P.toMeasure.map γ, k t s = l t s := by
  apply (ae_map_iff hγ.aemeasurable (measurableSet_eq_fun (k.measurable_coe hs)
    (l.measurable_coe hs))).mpr
  filter_upwards [(hk s hs).trans (hl s hs).symm] with X hx
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp hx

/-- One common exceptional set for all events if a fixed countable code
recovers both laws almost everywhere. -/
theorem conditional_unique_code (hγ : Measurable γ)
    (enc : Inside D → Coordinates.Code) (dec : Coordinates.Code → Inside D)
    (he : Measurable enc) (hd : Measurable dec)
    (ek : k.map (dec ∘ enc) =ᵐ[P.toMeasure.map γ] k)
    (el : l.map (dec ∘ enc) =ᵐ[P.toMeasure.map γ] l)
    (hk : conditionalLaw P D U γ k) (hl : conditionalLaw P D U γ l) :
    k =ᵐ[P.toMeasure.map γ] l :=
  Coordinates.ae_kernel_eq_of_ae_recover enc dec he hd ek el (conditional_unique_event hγ hk hl)

/-- The almost-everywhere version of `conditional_unique`. -/
theorem conditional_unique_ae (hγ : Measurable γ)
    (ks : RestrictionRows D (P.toMeasure.map γ) k)
    (ls : RestrictionRows D (P.toMeasure.map γ) l)
    (hk : conditionalLaw P D U γ k) (hl : conditionalLaw P D U γ l) :
    k =ᵐ[P.toMeasure.map γ] l := by
  let t : ↥(regionTests D) → Test := Subtype.val
  have t0 : ∃ i, t i = 0 := ⟨⟨0, by simp [regionTests]⟩, rfl⟩
  obtain ⟨enc, dec, he, hd, h⟩ := Coordinates.recover t t0
  exact conditional_unique_code hγ enc dec he hd
    (Coordinates.map_recover_ae t he hd h (K := k) ks)
    (Coordinates.map_recover_ae t he hd h (K := l) ls) hk hl

end Transition
end Conditional

namespace KernelVersions

/-- The laws sharing the same trace null sets for this domain. -/
def family (p : Parameters) (D : Domain) (s₀ : ℕ) : Set State :=
  referenceFamily p D s₀ ∪ {P | BoxLimit p P}

/-- Locally normal laws also ignore every common null set. -/
def extended (p : Parameters) (D : Domain) (s₀ : ℕ) : Set State :=
  family p D s₀ ∪ {P | LocallyNormal p P}

/-- The part of the specification used to compare versions. All domains
use the same lower cutoff for reference tori. -/
structure Context (p : Parameters) (K : Specification) (s₀ : ℕ) : Prop where
  density : UniformDensities p
  exists_box : ∃ P, BoxLimit p P
  exists_ref : ∀ D, (referenceFamily p D s₀).Nonempty
  sharp : ∀ D : Domain, SharpTrace D.val (extended p D s₀) (K.trace D)
  valid : ∀ D, validFor p D s₀ (K.trace D) (K.inside D)
  torus : ∀ (D : Domain) s, s₀ ≤ s → Encloses D.val s → ∀ P, Reference p s P →
    resamplingLaw P D.val (periodicExterior s D.val) (K.trace D) (K.inside D) (K.onTorus s D)
  box : ∀ (D : Domain) P, BoxLimit p P →
    resamplingLaw P D.val (exterior D.val) (K.trace D) (K.inside D) (K.resample D)

variable {p : Parameters} {K : Specification} {s₀ : ℕ} {D : Domain} {P Q : State}

theorem of_common (hc : CommonLaws p K) (hd : UniformDensities p) (he : ∃ P, BoxLimit p P) :
    ∃ s₀, Context p K s₀ := by
  obtain ⟨s₀, refs, h⟩ := hc
  refine ⟨s₀, hd, he, ?_, fun D => (h D).1, fun D => (h D).2.2.1,
    fun D s hs enc T ht => ((h D).2.1 s hs enc T ht).2.1, fun D => (h D).2.2.2.2.1⟩
  intro D
  obtain ⟨s, hs, hj, enc⟩ := encloses_large D.property.2 s₀
  obtain ⟨T, ht⟩ := (refs s hs hj).exists
  exact ⟨T, s, hs, enc, ht⟩

theorem of_bounded (h : BoundedMarkov p K) : ∃ s₀, Context p K s₀ :=
  of_common h.1 h.2.2.2.1 h.2.1

namespace Context

theorem trace_ac_ref (h : Context p K s₀)
    (hp : P ∈ extended p D s₀) (hq : Q ∈ referenceFamily p D s₀) :
    P.toMeasure.map (K.trace D) ≪ Q.toMeasure.map (K.trace D) := by
  have hin : Q ∈ extended p D s₀ := Or.inl (Or.inl hq)
  obtain ⟨s, _, enc, ht⟩ := hq
  obtain ⟨W, ho, hw, ac⟩ := CommonTrace.near_reference (D := D) (s₀ := s₀)
    h.density h.exists_box enc ht hp
  exact (h.sharp D).transfer hp hin ho hw ac

/-- Absolute continuity towards any reference or box limit. For a box
target use the lower local density bound on a neighborhood of the surface. -/
theorem trace_ac (h : Context p K s₀)
    (hp : P ∈ extended p D s₀) (hq : Q ∈ family p D s₀) :
    P.toMeasure.map (K.trace D) ≪ Q.toMeasure.map (K.trace D) := by
  rcases hq with hr | hb
  · exact h.trace_ac_ref hp hr
  obtain ⟨T, ht⟩ := h.exists_ref D
  refine (h.trace_ac_ref hp ht).trans ?_
  have hin : T ∈ extended p D s₀ := Or.inl (Or.inl ht)
  obtain ⟨s, _, ⟨z, hz⟩, hT⟩ := ht
  obtain ⟨W, ho, hDW, hW, hc⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure Metric.isOpen_ball hz
  obtain ⟨C, _, comp⟩ := h.density W ho (hc.isBounded.subset subset_closure) s T ⟨z, hW⟩ hT
  exact (h.sharp D).transfer hin (Or.inl (Or.inr hb)) ho (frontier_subset_closure.trans hDW)
    ((Measure.absolutelyContinuous_of_le (comp Q hb).2).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left C))

theorem trace_equiv (h : Context p K s₀)
    (hp : P ∈ family p D s₀) (hq : Q ∈ family p D s₀) :
    P.toMeasure.map (K.trace D) ≪ Q.toMeasure.map (K.trace D) ∧
    Q.toMeasure.map (K.trace D) ≪ P.toMeasure.map (K.trace D) :=
  ⟨h.trace_ac (Or.inl hp) hq, h.trace_ac (Or.inl hq) hp⟩

end Context

variable {k l : InteriorKernel D.val}

/-- The exceptional set is measurable, independent of the event and the law.
It may depend on the domain and on the two versions being compared. -/
def CommonEq (p : Parameters) (D : Domain) (s₀ : ℕ) (γ : TraceMap)
    (k l : InteriorKernel D.val) : Prop :=
  ∃ N : Set Trace, MeasurableSet N ∧
    (∀ P ∈ extended p D s₀, P.toMeasure.map γ N = 0) ∧ ∀ t ∉ N, k t = l t

theorem CommonEq.ae {γ : TraceMap} (e : CommonEq p D s₀ γ k l)
    (hp : P ∈ extended p D s₀) : k =ᵐ[P.toMeasure.map γ] l := by
  obtain ⟨N, _, hn, he⟩ := e
  have good : ∀ᵐ t ∂P.toMeasure.map γ, t ∉ N := by simpa [ae_iff] using hn P hp
  exact good.mono he

theorem Context.common_eq (h : Context p K s₀) (hq : Q ∈ family p D s₀)
    (e : k =ᵐ[Q.toMeasure.map (K.trace D)] l) : CommonEq p D s₀ (K.trace D) k l := by
  let μ := Q.toMeasure.map (K.trace D)
  let bad := {t | ¬ k t = l t}
  have hn : μ (toMeasurable μ bad) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp e
  refine ⟨toMeasurable μ bad, measurableSet_toMeasurable _ _,
    fun P hp => h.trace_ac hp hq hn, ?_⟩
  intro t ht
  exact by_contradiction fun ne => ht (subset_toMeasurable μ bad ne)

/-- A candidate may be selected on any one sufficiently large enclosing torus. -/
def OnReference (p : Parameters) (D : Domain) (s₀ : ℕ) (γ : TraceMap)
    (k : InteriorKernel D.val) : Prop :=
  ∃ s ≥ s₀, Encloses D.val s ∧ ∃ T, Reference p s T ∧
    conditionalLaw T D.val (periodicExterior s D.val) γ k

/-- A version in the enlarged class. The witness for genuine rows need
not be the reference used for the conditional identity. -/
def Version (p : Parameters) (D : Domain) (s₀ : ℕ) (γ : TraceMap)
    (k : InteriorKernel D.val) : Prop :=
  IsMarkovKernel k ∧ OnReference p D s₀ γ k ∧
    ∃ Q ∈ family p D s₀, RestrictionRows D.val (Q.toMeasure.map γ) k

namespace Context

/-- The support assumption is needed only under one law. The original
conditional equation is also needed only on one reference torus. -/
theorem unique (h : Context p K s₀) (hk : Version p D s₀ (K.trace D) k) :
    CommonEq p D s₀ (K.trace D) k (K.inside D) := by
  obtain ⟨mk, ⟨s, hs, enc, T, ht, ck⟩, Q, hq, rows⟩ := hk
  have ht' : T ∈ family p D s₀ := Or.inl ⟨s, hs, enc, ht⟩
  have val := h.valid D
  have : IsMarkovKernel (K.inside D) := val.1
  apply h.common_eq ht'
  exact Transition.conditional_unique_ae (h.sharp D).1
    ((h.trace_ac (Or.inl ht') hq).ae_le rows) (ae_of_all _ val.2.1) ck
    (val.2.2.1 s hs enc T ht)

/-- Arbitrary Markov extensions on a common trace null set are versions. -/
theorem version_of_common_eq (h : Context p K s₀) [IsMarkovKernel k]
    (e : CommonEq p D s₀ (K.trace D) k (K.inside D)) :
    Version p D s₀ (K.trace D) k := by
  obtain ⟨T, ht⟩ := h.exists_ref D
  have ht' : T ∈ family p D s₀ := Or.inl ht
  have eq := e.ae (Or.inl ht')
  obtain ⟨s, hs, enc, href⟩ := ht
  have val := h.valid D
  refine ⟨inferInstance, ⟨s, hs, enc, T, href,
    (val.2.2.1 s hs enc T href).congr_ae (h.sharp D).1 eq.symm⟩, T, ht', ?_⟩
  filter_upwards [eq] with t he
  rw [he]
  exact val.2.1 t

/-- Even a nonmeasurable exceptional set suffices when it is null and
the extension itself is a Markov kernel. -/
theorem version_of_null (h : Context p K s₀) [IsMarkovKernel k] (hq : Q ∈ family p D s₀)
    {N : Set Trace} (hn : Q.toMeasure.map (K.trace D) N = 0)
    (agree : ∀ t ∉ N, k t = K.inside D t) : Version p D s₀ (K.trace D) k := by
  apply h.version_of_common_eq
  apply h.common_eq hq
  have good : ∀ᵐ t ∂Q.toMeasure.map (K.trace D), t ∉ N := by simpa [ae_iff] using hn
  exact good.mono agree

/-- A common dictionary for the candidate and the true restrictions suffices.
Recovery is checked under just one trace law. -/
theorem version_of_code (h : Context p K s₀) [IsMarkovKernel k]
    (hk : OnReference p D s₀ (K.trace D) k) (hq : Q ∈ family p D s₀)
    (enc : Inside D.val → Coordinates.Code) (dec : Coordinates.Code → Inside D.val)
    (he : Measurable enc) (hd : Measurable dec)
    (recovers : ∀ X : SobolevField, dec (enc (observe D.val X.val)) = observe D.val X.val)
    (ek : k.map (dec ∘ enc) =ᵐ[Q.toMeasure.map (K.trace D)] k) :
    Version p D s₀ (K.trace D) k := by
  obtain ⟨s, hs, en, T, ht, ck⟩ := hk
  have hin : T ∈ family p D s₀ := Or.inl ⟨s, hs, en, ht⟩
  have val := h.valid D
  have : IsMarkovKernel (K.inside D) := val.1
  have el := Coordinates.map_recover (Subtype.val : ↥(regionTests D.val) → Test)
    he hd recovers (K := K.inside D) val.2.1
  apply h.version_of_common_eq
  apply h.common_eq hin
  exact Transition.conditional_unique_code (h.sharp D).1 enc dec he hd
    ((h.trace_ac (Or.inl hin) hq).ae_eq ek) (by rw [el]) ck
    (val.2.2.1 s hs en T ht)

theorem restriction_rows (h : Context p K s₀) (hk : Version p D s₀ (K.trace D) k)
    (hp : P ∈ extended p D s₀) : RestrictionRows D.val (P.toMeasure.map (K.trace D)) k := by
  obtain ⟨Q, hq, rows⟩ := hk.2.2
  exact (h.trace_ac hp hq).ae_le rows

/-- Two choices made on possibly different tori agree outside a single
measurable set which is null even for every locally normal law. -/
theorem versions_eq (h : Context p K s₀) (hk : Version p D s₀ (K.trace D) k)
    (hl : Version p D s₀ (K.trace D) l) : CommonEq p D s₀ (K.trace D) k l := by
  obtain ⟨T, ht⟩ := h.exists_ref D
  have hin : T ∈ family p D s₀ := Or.inl ht
  exact h.common_eq hin (((h.unique hk).ae (Or.inl hin)).trans
    ((h.unique hl).ae (Or.inl hin)).symm)

/-- Eventwise comparison propagates from a single reference without
any assumption on the support of the candidate. -/
theorem event [IsMarkovKernel k] (h : Context p K s₀)
    (hk : OnReference p D s₀ (K.trace D) k) (hp : P ∈ extended p D s₀)
    (A : Set (Inside D.val)) (ha : MeasurableSet A) :
    ∀ᵐ t ∂P.toMeasure.map (K.trace D), k t A = K.inside D t A := by
  obtain ⟨s, hs, enc, T, ht, ck⟩ := hk
  have val := h.valid D
  have : IsMarkovKernel (K.inside D) := val.1
  have hin : T ∈ referenceFamily p D s₀ := ⟨s, hs, enc, ht⟩
  exact (h.trace_ac_ref hp hin).ae_le (Transition.conditional_unique_event
    (h.sharp D).1 ck (val.2.2.1 s hs enc T ht) A ha)

theorem conditional_iff [IsMarkovKernel k] (h : Context p K s₀)
    (hk : OnReference p D s₀ (K.trace D) k) (hp : P ∈ extended p D s₀) (U : Set Space) :
    conditionalLaw P D.val U (K.trace D) k ↔
    conditionalLaw P D.val U (K.trace D) (K.inside D) := by
  have e (A : Set (Inside D.val)) (ha : MeasurableSet A) :
      (fun X => (k (K.trace D X)).real A) =ᵐ[P.toMeasure]
        (fun X => (K.inside D (K.trace D X)).real A) := by
    filter_upwards [ae_of_ae_map (h.sharp D).1.aemeasurable (h.event hk hp A ha)] with X hx
    exact congrArg ENNReal.toReal hx
  exact ⟨fun hc A ha => (e A ha).symm.trans (hc A ha),
    fun hc A ha => (e A ha).trans (hc A ha)⟩

/-- The equations at every enclosing reference and every box limit follow
from the equation at a single reference, even before imposing recovery. -/
theorem conditional_laws [IsMarkovKernel k] (h : Context p K s₀)
    (hk : OnReference p D s₀ (K.trace D) k) :
    (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
      conditionalLaw P D.val (periodicExterior s D.val) (K.trace D) k) ∧
    (∀ P, BoxLimit p P → conditionalLaw P D.val (exterior D.val) (K.trace D) k) := by
  have val := h.valid D
  constructor
  · intro s hs enc T ht
    have hin : T ∈ extended p D s₀ := Or.inl (Or.inl ⟨s, hs, enc, ht⟩)
    exact (h.conditional_iff hk hin _).mpr (val.2.2.1 s hs enc T ht)
  · intro Q hq
    exact (h.conditional_iff hk (P := Q) (Or.inl (Or.inr hq)) _).mpr (val.2.2.2 Q hq)

/-- Whole row equality also preserves the interior marginal in the original
resampling laws. Their compositions are unchanged. -/
theorem resampling_laws (h : Context p K s₀) (hk : Version p D s₀ (K.trace D) k) :
    (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
      resamplingLaw P D.val (periodicExterior s D.val) (K.trace D) k (K.onTorus s D)) ∧
    (∀ P, BoxLimit p P → resamplingLaw P D.val (exterior D.val) (K.trace D) k
      (K.resample D)) := by
  have e := h.unique hk
  constructor
  · intro s hs enc T ht
    have hin : T ∈ extended p D s₀ := Or.inl (Or.inl ⟨s, hs, enc, ht⟩)
    exact (h.torus D s hs enc T ht).congr_inside (h.sharp D).1 (e.ae hin).symm
  · intro Q hq
    exact (h.box D Q hq).congr_inside (h.sharp D).1
      (e.ae (P := Q) (Or.inl (Or.inr hq))).symm

end Context

/-- Replace just the interior kernels. Traces and both choices of the
resampling transitions stay fixed. -/
def replaceInside (K : Specification) (L : ∀ D : Domain, InteriorKernel D.val) :
    Specification := { K with inside := L }

namespace Context

/-- No intersection over domains is taken. Each domain may use its own
torus and its own exceptional set. -/
theorem dlr_iff (h : Context p K s₀) {L : ∀ D : Domain, InteriorKernel D.val}
    (hm : ∀ D, IsMarkovKernel (L D))
    (hl : ∀ D, OnReference p D s₀ (K.trace D) (L D)) (P : State) :
    DLR p (replaceInside K L) P ↔ DLR p K P := by
  have step (hp : LocallyNormal p P) (D : Domain) := by
    have : IsMarkovKernel (L D) := hm D
    exact h.conditional_iff (hl D) (P := P) (Or.inr hp) (exterior D.val)
  exact ⟨fun hp => ⟨hp.1, fun D => (step hp.1 D).mp (hp.2 D)⟩,
    fun hp => ⟨hp.1, fun D => (step hp.1 D).mpr (hp.2 D)⟩⟩

/-- Theorem 1.1, exceptional extensions. For each domain test nullity under
just one reference or box limit. The extensions have all the original
conditional laws and characterize exactly the same DLR states. -/
theorem null_change (h : Context p K s₀) {L : ∀ D : Domain, InteriorKernel D.val}
    (hm : ∀ D, IsMarkovKernel (L D))
    (change : ∀ D, ∃ Q ∈ family p D s₀, ∃ N : Set Trace,
      Q.toMeasure.map (K.trace D) N = 0 ∧ ∀ t ∉ N, L D t = K.inside D t) :
    (∀ D, Version p D s₀ (K.trace D) (L D)) ∧
    (∀ (D : Domain) s, s₀ ≤ s → Encloses D.val s → ∀ T, Reference p s T →
      conditionalLaw T D.val (periodicExterior s D.val) (K.trace D) (L D)) ∧
    (∀ (D : Domain) P, BoxLimit p P →
      conditionalLaw P D.val (exterior D.val) (K.trace D) (L D)) ∧
    (∀ P, DLR p (replaceInside K L) P ↔ DLR p K P) := by
  have ver (D : Domain) : Version p D s₀ (K.trace D) (L D) := by
    have : IsMarkovKernel (L D) := hm D
    obtain ⟨Q, hq, N, hn, he⟩ := change D
    exact h.version_of_null hq hn he
  have laws (D : Domain) := by
    have : IsMarkovKernel (L D) := hm D
    exact h.conditional_laws (ver D).2.1
  exact ⟨ver, fun D => (laws D).1, fun D => (laws D).2,
    h.dlr_iff hm (fun D => (ver D).2.1)⟩

end Context

end KernelVersions

end QuarticField
end
