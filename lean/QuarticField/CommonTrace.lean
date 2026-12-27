-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Transfer

/-!
# A common sharp trace from one reference law

Suppose that for every coordinate of a dense family of surface tests, all one-sided
smooth approximations converge in measure under one reference law `T` to one limit.
Then a single measurable trace carries these convergences under every law whose
marginal near the surface is absolutely continuous with respect to that of `T`.
The neighborhood of the surface may depend on the law.

Each coordinate of the trace is the upper limit of the field along one fixed sequence
of tests. Changing finitely many of these tests does not matter, so the coordinate is a
function of the restriction to any open neighborhood of the surface.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.CommonTrace

/-! ### Reading test sequences on an open set -/

/-- The coordinate of a test on the fields restricted to `W`, zero for other tests. -/
def reading (W : Set Space) (f : Test) (Y : Inside W) : ℝ :=
  if h : f ∈ regionTests W then Y ⟨f, h⟩ else 0

theorem measurable_reading (W : Set Space) (f : Test) : Measurable (reading W f) := by
  by_cases h : f ∈ regionTests W
  · have eq : reading W f = fun Y => Y ⟨f, h⟩ := funext fun Y => dite_eq_left h
    rw [eq]
    exact measurable_pi_apply _
  · have eq : reading W f = fun _ => 0 := funext fun Y => dite_eq_right h
    rw [eq]
    exact measurable_const

theorem reading_observe {W : Set Space} {f : Test} (h : f ∈ regionTests W) (X : Field) :
    reading W f (observe W X) = X f := dite_eq_left h

theorem reading_eventually {W : Set Space} {k : ℕ → Test}
    (hk : ∀ᶠ n in atTop, k n ∈ regionTests W) (X : Field) :
    (fun n => reading W (k n) (observe W X)) =ᶠ[atTop] fun n => X (k n) := by
  filter_upwards [hk] with n h
  exact reading_observe h X

/-- The upper limits of the field along a fixed sequence of tests for each coordinate. -/
def tailTrace (k : ℕ → ℕ → Test) : TraceMap :=
  fun X i => limsup (fun n => X (k i n)) atTop

theorem measurable_tailTrace (k : ℕ → ℕ → Test) : Measurable (tailTrace k) :=
  Measurable.of_eval fun i => Measurable.limsup fun n => measurable_pi_apply (k i n)

/-- The same upper limits, computed from the restriction to `W`. -/
def localTrace (W : Set Space) (k : ℕ → ℕ → Test) (Y : Inside W) : Trace :=
  fun i => limsup (fun n => reading W (k i n) Y) atTop

theorem measurable_localTrace (W : Set Space) (k : ℕ → ℕ → Test) :
    Measurable (localTrace W k) :=
  Measurable.of_eval fun i => Measurable.limsup fun n => measurable_reading W (k i n)

theorem localTrace_observe {W : Set Space} {k : ℕ → ℕ → Test}
    (hk : ∀ i, ∀ᶠ n in atTop, k i n ∈ regionTests W) :
    localTrace W k ∘ observe W = tailTrace k :=
  funext fun X => funext fun i => limsup_congr (reading_eventually (hk i) X)

/-! ### Transfer between two laws -/

/-- Almost sure convergence of tests to a fixed upper limit is an event of the
restriction to `W`, so it passes to laws which are absolutely continuous there. -/
theorem ae_transfer {P T : State} {W : Set Space} {k l : ℕ → Test}
    (hk : ∀ᶠ n in atTop, k n ∈ regionTests W) (hl : ∀ᶠ n in atTop, l n ∈ regionTests W)
    (hac : marginal P W ≪ marginal T W)
    (h : ∀ᵐ X ∂T.toMeasure,
      Tendsto (fun n => X (l n)) atTop (𝓝 (limsup (fun n => X (k n)) atTop))) :
    ∀ᵐ X ∂P.toMeasure,
      Tendsto (fun n => X (l n)) atTop (𝓝 (limsup (fun n => X (k n)) atTop)) := by
  let good (Y : Inside W) : Prop := Tendsto (fun n => reading W (l n) Y) atTop
    (𝓝 (limsup (fun n => reading W (k n) Y) atTop))
  have hm : MeasurableSet {Y | good Y} :=
    measurableSet_tendsto_fun (fun n => measurable_reading W (l n))
      (Measurable.limsup fun n => measurable_reading W (k n))
  have eq (X : Field) : good (observe W X) ↔
      Tendsto (fun n => X (l n)) atTop (𝓝 (limsup (fun n => X (k n)) atTop)) := by
    change Tendsto _ _ (𝓝 (limsup (fun n => reading W (k n) (observe W X)) atTop)) ↔ _
    rw [limsup_congr (reading_eventually hk X)]
    exact tendsto_congr' (reading_eventually hl X)
  have ht : ∀ᵐ Y ∂marginal T W, good Y :=
    (ae_map_iff (measurable_observe W).aemeasurable hm).mpr
      (h.mono fun X hX => (eq X).mpr hX)
  exact ((ae_map_iff (measurable_observe W).aemeasurable hm).mp (hac.ae_le ht)).mono
    fun X hX => (eq X).mp hX

/-- Convergence in measure to an upper limit read near the surface passes to every law
which is absolutely continuous there. -/
theorem measure_transfer {P T : State} {W : Set Space} {k g : ℕ → Test}
    (hk : ∀ᶠ n in atTop, k n ∈ regionTests W) (hg : ∀ᶠ n in atTop, g n ∈ regionTests W)
    (hac : marginal P W ≪ marginal T W)
    (h : TendstoInMeasure T.toMeasure (fun n X => X (g n)) atTop
      (fun X => limsup (fun n => X (k n)) atTop)) :
    TendstoInMeasure P.toMeasure (fun n X => X (g n)) atTop
      (fun X => limsup (fun n => X (k n)) atTop) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff
    fun n => (measurable_pi_apply (g n)).aestronglyMeasurable]
  intro a ha
  obtain ⟨b, hb, hab⟩ := (h.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨b, hb, ae_transfer (l := fun n => g (a (b n))) hk
    ((ha.tendsto_atTop.comp hb.tendsto_atTop).eventually hg) hac hab⟩

/-- A trace is read from an open side as soon as each coordinate is a limit in measure
of tests supported in that side. -/
theorem readFrom_of_tests {P : State} {U : Set Space} {γ : TraceMap}
    (h : ∀ i, ∃ g : ℕ → Test, (∀ n, g n ∈ regionTests U) ∧
      TendstoInMeasure P.toMeasure (fun n X => X (g n)) atTop (fun X => γ X i)) :
    ReadFrom P U γ := by
  have step (i : ℕ) : ∃ F : Inside U → ℝ, Measurable F ∧
      F ∘ observe U =ᵐ[P.toMeasure] (fun X => γ X i) := by
    obtain ⟨g, hg, hc⟩ := h i
    obtain ⟨F, hF, hP, _⟩ := common_read (Eventually.of_forall hg) hc hc
    exact ⟨F, hF, hP⟩
  choose F hF hP using step
  refine ⟨(fun Y i => F i Y) ∘ observe U,
    (Measurable.of_eval hF).comp (comap_measurable (observe U)), ?_⟩
  filter_upwards [ae_all_iff.mpr hP] with X hX
  exact funext fun i => (hX i).symm

/-! ### The common trace -/

variable {D : Set Space} {T : State} {family : Set State} {f : ℕ → Test}
  {Y : ℕ → Field → ℝ}

/-- All one-sided approximations of the coordinate tests `f` converge in measure to
the coordinates of `γ` under every law of the family. -/
def Carries (D : Set Space) (family : Set State) (f : ℕ → Test) (γ : TraceMap) : Prop :=
  ∀ i U, U = D ∨ U = exterior D → ∀ g, Approximates U (frontier D) (f i) g →
    ∀ P ∈ family, TendstoInMeasure P.toMeasure (fun n X => X (g n)) atTop (fun X => γ X i)

/-- One sharp trace for the reference law and all laws which are absolutely continuous
with respect to it in some open neighborhood of the surface. The neighborhood can depend
on the law. The trace is exactly a function of the restriction to any such neighborhood. -/
theorem exists_common_trace (dense : DenseOnSurface (frontier D) f)
    (approx : ∀ i U, U = D ∨ U = exterior D →
      ∃ g : ℕ → Test, Approximates U (frontier D) (f i) g)
    (limit : ∀ i U, U = D ∨ U = exterior D → ∀ g, Approximates U (frontier D) (f i) g →
      TendstoInMeasure T.toMeasure (fun n X => X (g n)) atTop (Y i))
    (near : ∀ P ∈ family, ∃ W, IsOpen W ∧ frontier D ⊆ W ∧ marginal P W ≪ marginal T W) :
    ∃ γ : TraceMap, SharpTrace D (insert T family) γ ∧
      Carries D (insert T family) f γ ∧
      (∀ i, (fun X => γ X i) =ᵐ[T.toMeasure] Y i) ∧
      ∀ W, IsOpen W → frontier D ⊆ W →
        ∃ F : Inside W → Trace, Measurable F ∧ γ = F ∘ observe W := by
  choose g₀ hg₀ using fun i => approx i D (Or.inl rfl)
  choose a ha hlim using fun i => (limit i D (Or.inl rfl) (g₀ i) (hg₀ i)).exists_seq_tendsto_ae
  let k (i n : ℕ) : Test := g₀ i (a i n)
  have hk (W : Set Space) (ho : IsOpen W) (hs : frontier D ⊆ W) (i : ℕ) :
      ∀ᶠ n in atTop, k i n ∈ regionTests W :=
    (ha i).tendsto_atTop.eventually ((hg₀ i).2.1 W ho (inter_subset_right.trans hs))
  have hY (i : ℕ) : (fun X => tailTrace k X i) =ᵐ[T.toMeasure] Y i := by
    filter_upwards [hlim i] with X hX
    exact hX.limsup_eq
  have near' : ∀ P ∈ insert T family,
      ∃ W, IsOpen W ∧ frontier D ⊆ W ∧ marginal P W ≪ marginal T W := by
    rintro P (rfl | hP)
    · exact ⟨univ, isOpen_univ, subset_univ _, Measure.AbsolutelyContinuous.rfl⟩
    · exact near P hP
  have carry : Carries D (insert T family) f (tailTrace k) := by
    intro i U hU g hg P hP
    obtain ⟨W, ho, hs, hac⟩ := near' P hP
    exact measure_transfer (hk W ho hs i) (hg.2.1 W ho (inter_subset_right.trans hs)) hac
      ((limit i U hU g hg).congr_right (hY i).symm)
  have side (P : State) (hP : P ∈ insert T family) (U : Set Space)
      (hU : U = D ∨ U = exterior D) : ReadFrom P U (tailTrace k) :=
    readFrom_of_tests fun i =>
      let ⟨g, hg⟩ := approx i U hU
      ⟨g, hg.1, carry i U hU g hg P hP⟩
  refine ⟨tailTrace k, ⟨measurable_tailTrace k, fun P hP =>
    ⟨side P hP D (Or.inl rfl), side P hP (exterior D) (Or.inr rfl)⟩,
    f, dense, fun i U hU => ⟨approx i U hU, carry i U hU⟩⟩, carry, hY, fun W ho hs => ?_⟩
  exact ⟨localTrace W k, measurable_localTrace W k, (localTrace_observe (hk W ho hs)).symm⟩

/-- The version with one open neighborhood `W` of the surface for the whole family. -/
theorem exists_common_trace_of_open {W : Set Space} (ho : IsOpen W) (hs : frontier D ⊆ W)
    (hac : ∀ P ∈ family, marginal P W ≪ marginal T W)
    (dense : DenseOnSurface (frontier D) f)
    (approx : ∀ i U, U = D ∨ U = exterior D →
      ∃ g : ℕ → Test, Approximates U (frontier D) (f i) g)
    (limit : ∀ i U, U = D ∨ U = exterior D → ∀ g, Approximates U (frontier D) (f i) g →
      TendstoInMeasure T.toMeasure (fun n X => X (g n)) atTop (Y i)) :
    ∃ γ : TraceMap, SharpTrace D (insert T family) γ ∧
      Carries D (insert T family) f γ ∧
      (∀ i, (fun X => γ X i) =ᵐ[T.toMeasure] Y i) ∧
      ∃ F : Inside W → Trace, Measurable F ∧ γ = F ∘ observe W := by
  obtain ⟨γ, sharp, carry, hY, read⟩ :=
    exists_common_trace dense approx limit fun P hP => ⟨W, ho, hs, hac P hP⟩
  exact ⟨γ, sharp, carry, hY, read W ho hs⟩

/-- Two traces carrying the same approximations agree almost surely under each law. -/
theorem Carries.unique {γ δ : TraceMap} {P : State} (hγ : Carries D family f γ)
    (hδ : Carries D family f δ) (hP : P ∈ family)
    (approx : ∀ i, ∃ g : ℕ → Test, Approximates D (frontier D) (f i) g) :
    γ =ᵐ[P.toMeasure] δ := by
  have step (i : ℕ) : (fun X => γ X i) =ᵐ[P.toMeasure] fun X => δ X i := by
    obtain ⟨g, hg⟩ := approx i
    exact tendstoInMeasure_ae_unique (hγ i D (Or.inl rfl) g hg P hP)
      (hδ i D (Or.inl rfl) g hg P hP)
  filter_upwards [ae_all_iff.mpr step] with X hX
  exact funext hX

theorem sharpTrace_mono {small : Set State} {γ : TraceMap} (sub : small ⊆ family)
    (h : SharpTrace D family γ) : SharpTrace D small γ := by
  obtain ⟨hm, read, f, dense, lim⟩ := h
  exact ⟨hm, fun P hP => read P (sub hP), f, dense, fun i U hU =>
    ⟨(lim i U hU).1, fun g hg P hP => (lim i U hU).2 g hg P (sub hP)⟩⟩

/-! ### The family of Theorem 1.1 -/

/-- Local comparison with one reference torus for every law in the family of
`CommonLaws`. The neighborhood depends on the second torus. -/
theorem near_reference {p : Parameters} {D : Domain} {s s₀ : ℕ} {T P : State}
    (h : UniformDensities p) (hex : ∃ Q, BoxLimit p Q) (hs : Encloses D.val s)
    (hT : Reference p s T)
    (hP : P ∈ referenceFamily p D s₀ ∪ {P | BoxLimit p P} ∪ {P | LocallyNormal p P}) :
    ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧ marginal P W ≪ marginal T W := by
  have finish {C : NNReal} {W : Set Space} (hle : marginal P W ≤ C • marginal T W) :
      marginal P W ≪ marginal T W :=
    (Measure.absolutelyContinuous_of_le hle).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left C)
  obtain ⟨z, hz⟩ := hs
  rcases hP with (⟨t, _, ⟨w, hw⟩, hS⟩ | hB) | hN
  · obtain ⟨W, ho, hDW, hW, hcomp⟩ := exists_open_between_and_isCompact_closure
      D.property.2.isCompact_closure (Metric.isOpen_ball.inter Metric.isOpen_ball)
      (subset_inter hz hw)
    obtain ⟨C, _, _, hle⟩ := h.compare hex ho (hcomp.isBounded.subset subset_closure)
      ⟨z, hW.trans inter_subset_left⟩ ⟨w, hW.trans inter_subset_right⟩ hT hS
    exact ⟨W, ho, frontier_subset_closure.trans hDW, finish hle⟩
  all_goals
    obtain ⟨W, ho, hDW, hW, hcomp⟩ := exists_open_between_and_isCompact_closure
      D.property.2.isCompact_closure Metric.isOpen_ball hz
    have hb := hcomp.isBounded.subset subset_closure
    refine ⟨W, ho, frontier_subset_closure.trans hDW, ?_⟩
  · obtain ⟨C, _, hle⟩ := h W ho hb s T ⟨z, hW⟩ hT
    exact finish (hle P hB).1
  · exact (h.normal_iff hex ho hb ⟨z, hW⟩ hT).mp (hN.2 W ho hb)

/-- The sharp trace required in `CommonLaws`, from uniform local densities and the
one-sided limits under a single reference torus enclosing the domain. -/
theorem exists_reference_trace {p : Parameters} {D : Domain} {s : ℕ} {T : State}
    {f : ℕ → Test} {Y : ℕ → Field → ℝ} (s₀ : ℕ)
    (h : UniformDensities p) (hex : ∃ Q, BoxLimit p Q) (hs : Encloses D.val s)
    (hT : Reference p s T) (dense : DenseOnSurface (frontier D.val) f)
    (approx : ∀ i U, U = D.val ∨ U = exterior D.val →
      ∃ g : ℕ → Test, Approximates U (frontier D.val) (f i) g)
    (limit : ∀ i U, U = D.val ∨ U = exterior D.val →
      ∀ g, Approximates U (frontier D.val) (f i) g →
        TendstoInMeasure T.toMeasure (fun n X => X (g n)) atTop (Y i)) :
    ∃ γ : TraceMap,
      SharpTrace D.val
        (referenceFamily p D s₀ ∪ {P | BoxLimit p P} ∪ {P | LocallyNormal p P}) γ ∧
      ∀ i, (fun X => γ X i) =ᵐ[T.toMeasure] Y i := by
  obtain ⟨γ, sharp, _, hY, _⟩ := exists_common_trace dense approx limit
    fun P hP => near_reference (s₀ := s₀) h hex hs hT hP
  exact ⟨γ, sharpTrace_mono (subset_insert _ _) sharp, hY⟩

end QuarticField.CommonTrace
end
