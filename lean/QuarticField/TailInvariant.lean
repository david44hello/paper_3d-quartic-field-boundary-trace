-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField

open ProbabilityTheory MeasurableSpace

namespace TailInvariant

/-- The field sigma-algebra restricted to a set of test coordinates. -/
abbrev coords (s : Set Test) : MeasurableSpace Field :=
  ⨆ f ∈ s, MeasurableSpace.comap (fun X : Field => X f) inferInstance

theorem coords_mono {s t : Set Test} (hst : s ⊆ t) : coords s ≤ coords t :=
  iSup_le fun f => iSup_le fun hf => le_iSup₂_of_le f (hst hf) le_rfl

theorem coords_le (s : Set Test) : coords s ≤ (inferInstance : MeasurableSpace Field) :=
  iSup_le fun f => iSup_le fun _ => (measurable_pi_apply f).comap_le

/-- Product measurability on the uncountable test space still uses just
countably many coordinates for any one event. -/
theorem countable_event {A : Set Field} (hA : MeasurableSet A) :
    ∃ s : Set Test, s.Countable ∧ MeasurableSet[coords s] A := by
  change MeasurableSet[⨆ f : Test, MeasurableSpace.comap (fun X : Field => X f)
    (inferInstance : MeasurableSpace ℝ)] A at hA
  rw [MeasurableSpace.measurableSet_iSup] at hA
  induction hA with
  | basic A h =>
    obtain ⟨f, hf⟩ := h
    exact ⟨{f}, countable_singleton _, (le_iSup₂_of_le f (mem_singleton f) le_rfl :
      MeasurableSpace.comap (fun X : Field => X f) inferInstance ≤ coords {f}) A hf⟩
  | empty => exact ⟨∅, countable_empty, @MeasurableSet.empty Field (coords ∅)⟩
  | compl A _ ih =>
    obtain ⟨s, hs, ha⟩ := ih
    exact ⟨s, hs, ha.compl⟩
  | iUnion A _ ih =>
    choose s hs ha using ih
    exact ⟨⋃ i, s i, countable_iUnion hs, MeasurableSet.iUnion fun i =>
      coords_mono (subset_iUnion s i) _ (ha i)⟩

/-- Reveal the first n+1 test coordinates. -/
def reveal (f : ℕ → Test) : Filtration ℕ (inferInstance : MeasurableSpace Field) where
  seq n := coords (f '' Iic n)
  mono' := fun _ _ h => coords_mono (image_mono (Iic_subset_Iic.mpr h))
  le' _ := coords_le _

theorem countable_coordinates {Y : Field → ℝ} (hY : Measurable Y) :
    ∃ f : ℕ → Test, Measurable[⨆ n, reveal f n] Y := by
  obtain ⟨b, hb, eb⟩ := (inferInstance : CountablyGenerated ℝ).isCountablyGenerated
  have aux (u : ↥b) : MeasurableSet (Y ⁻¹' u.val) := by
    apply hY
    rw [eb]
    exact measurableSet_generateFrom u.property
  choose s hs hu using fun u => countable_event (aux u)
  let _ : Countable ↥b := hb.to_subtype
  obtain ⟨f, hf⟩ := ((countable_iUnion hs).insert (0 : Test)).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨f, ?_⟩
  refine Measurable.mono (mb := generateFrom b) ?_ le_rfl eb.le
  refine @measurable_generateFrom Field ℝ (⨆ n, reveal f n) b Y ?_
  intro t ht
  let u : ↥b := ⟨t, ht⟩
  have hle : coords (s u) ≤ ⨆ n, reveal f n := by
    refine iSup_le fun g => iSup_le fun hg => ?_
    have hgf : g ∈ range f := by
      rw [← hf]
      exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨u, hg⟩)
    obtain ⟨j, rfl⟩ := hgf
    refine le_iSup_of_le j ?_
    change _ ≤ coords (f '' Iic j)
    exact le_iSup₂_of_le (f j) (mem_image_of_mem f (mem_Iic.mpr (le_refl j))) le_rfl
  exact hle _ (hu u)

/-- A single translation moves every support in a finite family away
from the closure of the domain. -/
theorem move_finite (D : Domain) {s : Set Test} (hs : s.Finite) :
    ∃ z : Space, ∀ f ∈ s, translateTest z f ∈ regionTests (exterior D.val) := by
  have hc : IsCompact (⋃ f ∈ s, tsupport f) :=
    hs.isCompact_biUnion fun f _ => f.hasCompactSupport
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := D.property.2.closure.exists_norm_le
  obtain ⟨z, hz⟩ := exists_norm_eq Space (show 0 ≤ |B + R| + 1 by positivity)
  refine ⟨z, ?_⟩
  intro f hf x hx hD
  have hx' : x - z ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.add (continuous_const (y := -z))) hx
  have h₁ := hR _ (mem_iUnion₂.mpr ⟨f, hf, hx'⟩)
  have h₂ := hB x hD
  have h₃ := norm_sub_le x (x - z)
  rw [sub_sub_cancel, hz] at h₃
  linarith [le_abs_self (B + R)]

theorem exterior_shift (D : Domain) (f : ℕ → Test) (n : ℕ) :
    ∃ z : Space, Measurable[regionSigma (exterior D.val), reveal f n] (translateField z) := by
  obtain ⟨z, hz⟩ := move_finite D ((finite_Iic n).image f)
  refine ⟨z, ?_⟩
  have hobs : Measurable[regionSigma (exterior D.val)] (observe (exterior D.val)) :=
    Measurable.of_comap_le le_rfl
  intro A hA
  change MeasurableSet[coords (f '' Iic n)] A at hA
  have hle : coords (f '' Iic n) ≤ MeasurableSpace.map (translateField z)
      (regionSigma (exterior D.val)) := by
    refine iSup_le fun g => iSup_le fun hg => ?_
    rintro _ ⟨T, hT, rfl⟩
    let i : ↥(regionTests (exterior D.val)) := ⟨translateTest z g, hz g hg⟩
    exact ((measurable_pi_apply i).comp hobs) hT
  exact hle _ hA

/-- Bounded martingale approximations, each read from finitely many tests.
Clipping keeps the bound even on exceptional fields. -/
theorem finite_approx (P : State) {Y : Field → ℝ} (hY : Measurable Y)
    {C : ℝ} (hb : ∀ X, |Y X| ≤ C) :
    ∃ (f : ℕ → Test) (u : ℕ → Field → ℝ), (∀ n, Measurable[reveal f n] (u n)) ∧
      (∀ n X, |u n X| ≤ C) ∧ TendstoInMeasure P.toMeasure u atTop Y := by
  obtain ⟨f, hf⟩ := countable_coordinates hY
  have hi : Integrable Y P.toMeasure := Integrable.of_bound hY.aestronglyMeasurable C
    (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hb X)
  have heq := condExp_of_stronglyMeasurable (iSup_le (reveal f).le) hf.stronglyMeasurable hi
  have ht := tendsto_ae_condExp (μ := P.toMeasure) (ℱ := reveal f) Y
  rw [heq] at ht
  let u := fun n X => min C (max (-C) (P.toMeasure[Y | reveal f n] X))
  have hu (n) : Measurable[reveal f n] (u n) :=
    measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
  refine ⟨f, u, hu, ?_, tendstoInMeasure_of_tendsto_ae
    (fun n => ((hu n).mono ((reveal f).le n) le_rfl).aestronglyMeasurable) ?_⟩
  · intro n X
    exact abs_le.mpr ⟨le_min ((abs_le.mp (hb X)).1.trans (abs_le.mp (hb X)).2)
      (le_max_left _ _), min_le_left _ _⟩
  · filter_upwards [ht] with X hX
    have hl : Tendsto (fun n => u n X) atTop (𝓝 (min C (max (-C) (Y X)))) :=
      tendsto_const_nhds.min (tendsto_const_nhds.max hX)
    rwa [max_eq_right (abs_le.mp (hb X)).1, min_eq_right (abs_le.mp (hb X)).2] at hl

variable {P : State} {Y : Field → ℝ}

theorem preserving (hP : Invariant P) (z : Space) :
    MeasurePreserving (translateField z) P.toMeasure P.toMeasure := by
  refine ⟨measurable_translateField z, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, hP z]

/-- Both invariances are used separately at each n. There is no need
for a common exceptional set over the uncountable group of shifts. -/
theorem shift_limit (hP : Invariant P) (hY : Measurable Y)
    (hinv : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y)
    {u : ℕ → Field → ℝ} (hu : ∀ n, Measurable (u n))
    (ht : TendstoInMeasure P.toMeasure u atTop Y) (z : ℕ → Space) :
    TendstoInMeasure P.toMeasure (fun n => u n ∘ translateField (z n)) atTop Y := by
  refine tendstoInMeasure_iff_norm.mpr fun ε he =>
    (tendstoInMeasure_iff_norm.mp ht ε he).congr' (Eventually.of_forall fun n => ?_)
  have hm : MeasurableSet {X | ε ≤ ‖u n X - Y X‖} :=
    measurableSet_le measurable_const ((hu n).sub hY).norm
  rw [← (preserving hP (z n)).measure_preimage hm.nullMeasurableSet]
  apply measure_congr
  filter_upwards [hinv (z n)] with X hX
  simp only [Function.comp_apply] at hX
  simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, hX]

/-- Shift the finite approximations outside the given domain. The limsup
of an almost surely convergent subsequence gives the exterior version. -/
theorem bounded_exterior (hP : Invariant P) (hY : Measurable Y)
    (hinv : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y)
    {C : ℝ} (hb : ∀ X, |Y X| ≤ C) (D : Domain) :
    AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure := by
  obtain ⟨f, u, hu, _, ht⟩ := finite_approx P hY hb
  choose z hz using exterior_shift D f
  have hm (n) : Measurable[regionSigma (exterior D.val)] (u n ∘ translateField (z n)) :=
    (hu n).comp (hz n)
  obtain ⟨k, _, hk⟩ := (shift_limit hP hY hinv
    (fun n => (hu n).mono ((reveal f).le n) le_rfl) ht z).exists_seq_tendsto_ae
  exact ⟨_, (Measurable.limsup fun n => hm (k n)).stronglyMeasurable,
    hk.mono fun _ h => h.limsup_eq.symm⟩

end TailInvariant

variable {P : State} {Y : Field → ℝ}

/-- Invariance makes a measurable observable readable from every open
exterior up to null sets. The bounded transform avoids moment assumptions. -/
theorem Invariant.exterior_of_measurable (hP : Invariant P) (hY : Measurable Y)
    (hinv : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y) (D : Domain) :
    AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure := by
  have hb (X : Field) : |Real.arctan (Y X)| ≤ Real.pi / 2 :=
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  obtain ⟨v, hv, heq⟩ := TailInvariant.bounded_exterior hP
    (Real.continuous_arctan.measurable.comp hY) (fun z => (hinv z).fun_comp Real.arctan) hb D
  have ht : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from
      funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨Real.tan ∘ v, (ht.comp hv.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [heq] with X hX
  exact (Real.tan_arctan (Y X)).symm.trans (congrArg Real.tan hX)

/-- Every almost surely invariant real observable admits a version measurable
from the open exterior of each bounded domain, as used in the two-state argument. -/
theorem Invariant.aestronglyMeasurable_exterior (hP : Invariant P)
    (hY : AEStronglyMeasurable Y P.toMeasure)
    (hinv : ∀ z, Y ∘ translateField z =ᵐ[P.toMeasure] Y) (D : Domain) :
    AEStronglyMeasurable[regionSigma (exterior D.val)] Y P.toMeasure := by
  obtain ⟨v, hv, heq⟩ := hY
  refine (hP.exterior_of_measurable hv.measurable (fun z => ?_) D).congr heq.symm
  have hshift := (TailInvariant.preserving hP z).quasiMeasurePreserving.tendsto_ae
  exact (heq.symm.comp_tendsto hshift).trans ((hinv z).trans heq)

end QuarticField
end
