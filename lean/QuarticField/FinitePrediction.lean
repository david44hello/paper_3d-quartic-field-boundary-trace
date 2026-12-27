-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ScreenBox
public import QuarticField.GridTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open ExteriorTests CommonTrace GridSurface SharpEnergy Infrared Threshold

variable {p : Parameters} {D : Domain} {s N : ℕ} {T Q : State} {γ : TraceMap}
  {f : ℕ → Test} {K : Set Space} {F : Field → ℝ}

/-- The finite prediction estimate requires only continuous functions of a
finite list of smears of the actual layer. There is no continuum conditional
law, limit of these functions, or comparison between volumes in this input. -/
def FiniteApprox (p : Parameters) (D : Domain) (s : ℕ) (f : ℕ → Test)
    (F : Field → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (j : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ),
    Continuous G ∧ (∀ z, G z ∈ Icc 0 1) ∧
      ∀ᶠ n in atTop, (∫ φ, |layer p D F n (torusField n s φ) -
        G (fun i => smear (smears (Prediction.frontier_compact D) s (f (j i)) n) φ)|
          ∂(periodic p n s).toMeasure) ≤ ε

theorem observation_gap (p : Parameters) (D : Domain) (s n : ℕ) (f : ℕ → Test)
    {d : ℕ} (j : Fin d → ℕ) {G : (Fin d → ℝ) → ℝ} (hg : Continuous G)
    {V : Field → ℝ} (hv : Measurable V) :
    gap (torusState p n s) V (G ∘ observations (Prediction.frontier_compact D) s f j n) =
      ∫ φ, |V (torusField n s φ) -
        G (fun i => smear (smears (Prediction.frontier_compact D) s (f (j i)) n) φ)|
        ∂(periodic p n s).toMeasure :=
  integral_observations (Prediction.frontier_compact D) p s f j n (H := fun X z => |V X - G z|)
    ((hv.comp measurable_fst).sub (hg.measurable.comp measurable_snd)).abs

theorem approx_of_finite {fam : Set State} (ht : T ∈ fam)
    (hγ : Measurable γ) (carry : Carries D.val fam f γ)
    (h : PhaseInputs p) (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (ref : Reference p s T) (hf : unit F)
    (est : FiniteApprox p D s f F) :
    Approx p s T D γ (layer p D F) := by
  intro W ho hw ε he
  obtain ⟨d,j,G,hg,hb,ha⟩ := est (ε/2) (half_pos he)
  obtain ⟨V,hv,hv',hW,hT,hv''⟩ := carry.smooth_coordinates hγ D.property ht heat hk hs small
    (h.gaussian p.mass) h.pair h.chart hq ref (fun i => smears (Prediction.frontier_compact D) s (f i))
    j (fun i => inter_subset_right.trans room)
    (fun i => smears_controlled D.property hs room (f (j i)))
    (fun i => smears_weak D.property (room.trans (interior_subset.trans hs)) (f (j i)))
    hg hb ho hw (half_pos he)
  let A := fun t : Trace => G (fun i => t (j i))
  have hm : Measurable A := hg.measurable.comp
    (Measurable.of_eval fun i => measurable_pi_apply (j i))
  have hua : unit (A ∘ γ) := ⟨hm.comp hγ,fun _ => hb _⟩
  have huv : unit V := ⟨hv.1,hv'⟩
  refine ⟨V,A,hv,huv,hW,hm,hua.int T,hT.trans (half_le_self he.le),?_⟩
  filter_upwards [ha,hv''] with n hn h'
  have hu : unit (layer p D F n) := mean_unit _ _ _ hf
  let Z := observations (Prediction.frontier_compact D) s f j n
  have hz : unit (G ∘ Z) := ⟨hg.measurable.comp (observations_measurable _ _ _ _ _),fun _ => hb _⟩
  refine (gap_add (hu.int _) (hz.int _) (huv.int _)).trans ?_
  rw [gap_symm _ (G ∘ Z) V]
  unfold Z
  rw [observation_gap p D s n f j hg hu.1,observation_gap p D s n f j hg hv.1]
  exact (add_le_add hn h').trans_eq (add_halves ε)

/-- Construct the common version with a prescribed countable dense family.
This permits including the smooth observation tests from every scale. -/
theorem prescribed_for {fam : Set State} (hq : FieldLaw Q)
    (hk : IsCompact K) (hsu : frontier D.val ⊆ interior K)
    (hen : Energy Q K) (hf : DenseOnSurface (frontier D.val) f)
    (near : ∀ P ∈ fam, ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧ marginal P W ≪ marginal Q W) :
    ∃ γ : TraceMap, SharpTrace D.val fam γ ∧ Carries D.val fam f γ := by
  obtain ⟨C,B,hc,_,G,hG,hqf⟩ := hen
  choose Y _ hlim using fun i => trace_exists (f := f i) hq hk
    (inter_subset_right.trans hsu) hc hG hqf
  obtain ⟨γ,sharp,carry,_⟩ := exists_common_trace (Y := Y) hf
    (fun i => both_sides D.property.1 (SurfaceGrowth.surface_growth D.property) (f i))
    (fun i U _ g hg => (hlim i U g hg).2) near
  exact ⟨γ,sharpTrace_mono (subset_insert _ _) sharp,
    fun i U hu g hg P hp => carry i U hu g hg P (mem_insert_of_mem _ hp)⟩

theorem prescribed (hd : UniformDensities p) (he : ∃ P, BoxLimit p P)
    (hs : Encloses D.val s) (ht : Reference p s T)
    (hq : FieldLaw Q) (hac : T.toMeasure ≪ Q.toMeasure)
    (hk : IsCompact K) (hsu : frontier D.val ⊆ interior K)
    (hen : Energy Q K) (hf : DenseOnSurface (frontier D.val) f) (N : ℕ) :
    ∃ γ : TraceMap, SharpTrace D.val (family p D N) γ ∧ Carries D.val (family p D N) f γ := by
  apply prescribed_for hq hk hsu hen hf
  intro P hp
  obtain ⟨W,ho,hW,hp'⟩ := near_reference hd he hs ht hp
  exact ⟨W,ho,hW,hp'.trans (hac.map (measurable_observe W))⟩

def FiniteEstimates (p : Parameters) (D : Domain) (s : ℕ) (f : ℕ → Test) : Prop :=
  ∀ {d : ℕ} (b : Fin d → Test) (a : Fin d → ℝ) (k : ℕ),
    (∀ i, Orthants.Positive D.val (b i)) → FiniteApprox p D s f (Ramp.cylinder b a k)

theorem from_finite (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (enc : Encloses D.val s) (hq : Reference (FieldTilt.zero p) s Q)
    (ref : Reference p s T) (hac : T.toMeasure ≪ Q.toMeasure)
    (hf : DenseOnSurface (frontier D.val) f) (est : FiniteEstimates p D s f) :
    ∃ (γ : TraceMap) (k : InteriorKernel D.val),
      SharpTrace D.val (family p D 0) γ ∧ validFor p D 0 γ k := by
  have hx := ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison
  have hen := smooth_energy (Heat.sampling heat hk hs small) hk (h.gaussian p.mass)
    h.pair h.chart hq
  obtain ⟨γ,hγ,carry⟩ := prescribed (uniform_densities h.spin h.comparison) hx enc ref hq.2.1
    hac hk room hen hf 0
  have ht : T ∈ family p D 0 := Or.inl (Or.inl ⟨s,Nat.zero_le _,enc,ref⟩)
  refine ⟨γ,_,hγ,valid h.spin h.comparison hx hγ (Nat.zero_le _) enc ref ?_⟩
  intro d b a k hb
  exact ⟨_, layer_ramp p D hb a k,approx_of_finite ht hγ.1 carry h heat hk hs room small
    hq ref (Test01.ramp hb a k).basic (est b a k hb)⟩

end Prediction

end QuarticField
end
