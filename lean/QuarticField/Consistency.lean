-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary
public import QuarticField.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory

/-- Exterior observations are ordered by inclusion of their test supports. -/
theorem regionSigma_mono {U V : Set Space} (sub : U ⊆ V) :
    regionSigma U ≤ regionSigma V := by
  have inc : regionTests U ⊆ regionTests V := fun _ h => Subset.trans h sub
  let restrict : Inside V → Inside U := fun x f => x ⟨f.val, inc f.property⟩
  have meas : Measurable restrict :=
    Measurable.of_eval fun f => measurable_pi_apply (⟨f.val, inc f.property⟩ : ↥(regionTests V))
  have obs : Measurable[regionSigma V] (observe V) := Measurable.of_comap_le le_rfl
  exact (meas.comp obs).comap_le

theorem exterior_antitone {D E : Set Space} (sub : D ⊆ E) :
    regionSigma (exterior E) ≤ regionSigma (exterior D) :=
  regionSigma_mono (compl_subset_compl.mpr (closure_mono sub))

theorem periodicExterior_antitone (s : ℕ) {D E : Set Space} (sub : D ⊆ E) :
    regionSigma (periodicExterior s E) ≤ regionSigma (periodicExterior s D) :=
  regionSigma_mono fun _ h k hk => h k (closure_mono sub hk)

namespace Transition

def eval (R : Kernel Field Field) (f : Field → ℝ) (X : Field) :=
  ∫ Y, f Y ∂R X

def TestBound (f : Field → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ X, |f X| ≤ C

variable {P : State} {R T : Kernel Field Field} {f : Field → ℝ}

theorem TestBound.integrable (hf : TestBound f) (μ : Measure Field) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C
    (ae_of_all μ fun x => by simpa using hC x)

theorem TestBound.eval [IsMarkovKernel R] (hf : TestBound f) : TestBound (eval R f) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨(hf.1.stronglyMeasurable.integral_kernel (κ := R)).measurable, C, ?_⟩
  intro x
  simpa [Transition.eval] using norm_integral_le_of_norm_le_const
    (μ := R x) (f := f) (C := C) (ae_of_all _ fun y => by simpa using hC y)

theorem eval_comp [IsMarkovKernel R] [IsMarkovKernel T] (hf : TestBound f) :
    eval (R ∘ₖ T) f = eval T (eval R f) := by
  funext x
  exact Kernel.integral_comp (hf.integrable ((R ∘ₖ T) x))

/-- The two orders of sampling give the same result on each bounded test.
The exceptional set may depend on the test until the countable-class step. -/
theorem nested [IsMarkovKernel R] [IsMarkovKernel T]
    {U V : Set Space} (hVU : regionSigma V ≤ regionSigma U)
    (hR : resamples P U R) (hT : resamples P V T) (hf : TestBound f) :
    eval (R ∘ₖ T) f =ᵐ[P.toMeasure] eval T f ∧
    eval (T ∘ₖ R) f =ᵐ[P.toMeasure] eval T f := by
  have h₁ : eval R f =ᵐ[P.toMeasure] P.toMeasure[f | regionSigma U] := hR f hf.1 hf.2
  have h₂ : eval T f =ᵐ[P.toMeasure] P.toMeasure[f | regionSigma V] := hT f hf.1 hf.2
  rw [eval_comp hf, eval_comp hf]
  constructor
  · have he := TestBound.eval (R := R) hf
    exact (hT _ he.1 he.2).trans ((condExp_congr_ae h₁).trans
      ((condExp_condExp_of_le hVU (regionSigma_le U)).trans h₂.symm))
  · have he := TestBound.eval (R := T) hf
    refine (hR _ he.1 he.2).trans ((condExp_congr_ae h₂).trans ?_)
    rw [condExp_of_stronglyMeasurable (regionSigma_le U)
      (stronglyMeasurable_condExp.mono hVU) integrable_condExp]
    exact h₂.symm

theorem ae_eval_sets {K L : Kernel Field Field} [IsMarkovKernel K] [IsMarkovKernel L]
    (htest : ∀ g, TestBound g → eval K g =ᵐ[P.toMeasure] eval L g)
    (s : Set Field) (hs : MeasurableSet s) : ∀ᵐ X ∂P.toMeasure, K X s = L X s := by
  have hb : TestBound (s.indicator fun _ => (1 : ℝ)) := by
    refine ⟨measurable_const.indicator hs, 1, ?_⟩
    intro X
    by_cases h : X ∈ s <;> simp [h]
  filter_upwards [htest _ hb] with X h
  change (∫ Y, s.indicator (1 : Field → ℝ) Y ∂K X) =
    ∫ Y, s.indicator (1 : Field → ℝ) Y ∂L X at h
  rw [integral_indicator_one hs, integral_indicator_one hs] at h
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp h

/-- For each fixed nested pair the exceptional set can be chosen
independently of all the test functions and measurable sets. -/
theorem nested_kernels {U V D E : Set Space} {γ δ : TraceMap}
    {k : InteriorKernel D} {l : InteriorKernel E}
    (hVU : regionSigma V ≤ regionSigma U)
    (hR : resamplingLaw P D U γ k R) (hT : resamplingLaw P E V δ l T) :
    consistent P R T := by
  have : IsMarkovKernel R := hR.1
  have : IsMarkovKernel T := hT.1
  obtain ⟨enc, dec, he, hd, h⟩ := Coordinates.recover (id : Test → Test) ⟨0, rfl⟩
  have eR := Coordinates.map_recover id he hd h (K := R) hR.2.1
  have eT := Coordinates.map_recover id he hd h (K := T) hT.2.1
  have n := fun g (hg : TestBound g) => nested hVU hR.2.2.2 hT.2.2.2 hg
  constructor
  · apply Coordinates.ae_kernel_eq enc dec he hd _ eT
    · exact ae_eval_sets (fun g hg => (n g hg).1)
    · rw [Kernel.map_comp, eR]
  · apply Coordinates.ae_kernel_eq enc dec he hd _ eT
    · exact ae_eval_sets (fun g hg => (n g hg).2)
    · rw [Kernel.map_comp, eT]

/-- Two versions of the conditional law of a restriction coincide as
measures, outside one null set for the trace marginal. -/
theorem conditional_unique {D U : Set Space} {γ : TraceMap}
    (hγ : Measurable γ) {k l : InteriorKernel D} [IsMarkovKernel k] [IsMarkovKernel l]
    (ks : ∀ t, ∃ ν : ProbabilityMeasure SobolevField,
      (ν : Measure SobolevField).map (fun X => observe D X.val) = k t)
    (ls : ∀ t, ∃ ν : ProbabilityMeasure SobolevField,
      (ν : Measure SobolevField).map (fun X => observe D X.val) = l t)
    (hk : conditionalLaw P D U γ k) (hl : conditionalLaw P D U γ l) :
    k =ᵐ[P.toMeasure.map γ] l := by
  let t : ↥(regionTests D) → Test := Subtype.val
  have t0 : ∃ i, t i = 0 := ⟨⟨0, by simp [regionTests]⟩, rfl⟩
  obtain ⟨enc, dec, he, hd, h⟩ := Coordinates.recover t t0
  have ek := Coordinates.map_recover t he hd h (K := k) ks
  have el := Coordinates.map_recover t he hd h (K := l) ls
  refine Coordinates.ae_kernel_eq enc dec he hd ek el ?_
  intro s hs
  apply (ae_map_iff hγ.aemeasurable (measurableSet_eq_fun (k.measurable_coe hs)
    (l.measurable_coe hs))).mpr
  filter_upwards [(hk s hs).trans (hl s hs).symm] with X hx
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp hx

/-- An interior marginal of a resampling transition acts as the
conditional law of the interior. -/
theorem interior {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    (h : resamplingLaw P D U γ k R) : conditionalLaw P D U γ k := by
  intro A hA
  have hm := measurable_observe D hA
  let g : Field → ℝ := (observe D ⁻¹' A).indicator (fun _ => 1)
  have hb : TestBound g := by
    refine ⟨measurable_const.indicator hm, 1, ?_⟩
    intro X
    by_cases hx : X ∈ observe D ⁻¹' A <;> simp [g, hx]
  refine EventuallyEq.trans ?_ (h.2.2.2 _ hb.1 hb.2)
  filter_upwards [h.2.2.1] with X hx
  change (k (γ X)).real A = ∫ Y, (observe D ⁻¹' A).indicator (1 : Field → ℝ) Y ∂R X
  rw [integral_indicator_one hm, ← hx, measureReal_def, Measure.map_apply (measurable_observe D) hA]
  rfl

/-- The measure-theoretic step of Proposition 5.1 after constructing the
actual trace, interior laws and resampling transitions. -/
theorem common {p : Parameters} {K : Specification} {s₀ : ℕ}
    (refs : ∀ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) → ∃! T, Reference p s T)
    (tr : ∀ D : Domain, SharpTrace D.val
      ((referenceFamily p D s₀ ∪ {P | BoxLimit p P}) ∪ {P | LocallyNormal p P}) (K.trace D))
    (ki : ∀ D : Domain, IsMarkovKernel (K.inside D))
    (support : ∀ (D : Domain) t, ∃ ν : ProbabilityMeasure SobolevField,
      (ν : Measure SobolevField).map (fun X => observe D.val X.val) = K.inside D t)
    (tor : ∀ (D : Domain) s, s₀ ≤ s → Encloses D.val s → ∀ P, Reference p s P →
      ReadFrom P (periodicExterior s D.val) (K.trace D) ∧
      resamplingLaw P D.val (periodicExterior s D.val) (K.trace D) (K.inside D) (K.onTorus s D))
    (box : ∀ (D : Domain) P, BoxLimit p P →
      resamplingLaw P D.val (exterior D.val) (K.trace D) (K.inside D) (K.resample D)) :
    CommonLaws p K := by
  refine ⟨s₀, refs, ?_⟩
  intro D
  have val : validFor p D s₀ (K.trace D) (K.inside D) :=
    ⟨ki D, support D, fun s hs he Q hQ => interior (tor D s hs he Q hQ).2,
      fun Q hQ => interior (box D Q hQ)⟩
  refine ⟨tr D, ?_, val, ?_, box D, ?_⟩
  · intro s hs he Q hQ
    obtain ⟨read, res⟩ := tor D s hs he Q hQ
    exact ⟨read, res, fun E h hE =>
      nested_kernels (periodicExterior_antitone s h) res (tor E s hs hE Q hQ).2⟩
  · intro k hk Q hQ
    have : IsMarkovKernel k := hk.1
    have : IsMarkovKernel (K.inside D) := ki D
    rcases hQ with ⟨s, hs, he, hQ⟩ | hQ
    · exact conditional_unique (tr D).1 hk.2.1 (support D)
        (hk.2.2.1 s hs he Q hQ) (val.2.2.1 s hs he Q hQ)
    · exact conditional_unique (tr D).1 hk.2.1 (support D)
        (hk.2.2.2 Q hQ) (val.2.2.2 Q hQ)
  · intro E h Q hQ
    exact nested_kernels (exterior_antitone h) (box D Q hQ) (box E Q hQ)

end Transition

end QuarticField
end
