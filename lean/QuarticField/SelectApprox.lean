-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PredictorSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open Denoise JointPredictor Prediction Infrared CommonTrace

variable {p : Parameters} {D W : Set Space} {E : Domain} {s d : ℕ} {Q : State}
  {f : ℕ → Test} {v : ℕ → Field → ℝ}

/-- The local prediction problem posed directly on the reference mesh.
Only the observation tests have to be held fixed. The predictors can
change with n, with a common Lipschitz constant for each tolerance. -/
def Varying (p : Parameters) (D : Set Space) (E : Domain) (s : ℕ)
    (f : ℕ → Test) (v : ℕ → Field → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (j : Fin d → ℕ) (g : ℕ → Vec d → ℝ) (L : ℝ),
      Shared D E f j ∧ (∀ n z, |g n z| ≤ 1) ∧
      (∀ n x y, dist (g n x) (g n y) ≤ L * dist x y) ∧
      ∀ᶠ n in atTop, (∫ φ, (v n (torusField n s φ) -
        g n (gridVector (frontier_compact E) s f j n φ))^2 ∂(periodic p n s).toMeasure) ≤ ε

theorem tight (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (dense : DenseOnSurface (frontier E.val) f) {K : Set Space} (hk : IsCompact K)
    (hs : K ⊆ chart s) (room : frontier E.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (enc : Encloses E.val s)
    (j : Fin d → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : Set (Vec d), IsCompact L ∧ ∀ n,
      (periodic p n s).toMeasure.real (gridVector (frontier_compact E) s f j n ⁻¹' Lᶜ) ≤ ε := by
  obtain ⟨T,heq,hw⟩ := FieldTilt.at_field p h.chart (s := s) (Q := Q) hq.2
  have ht : Reference p s T := ⟨hq.1,hw⟩
  have hac : T.toMeasure ≪ Q.toMeasure := by rw [heq]; exact tilted_absolutelyContinuous _ _
  have hx := ReferencePair.box_exists h.bound h.chart h.modes h.spin h.comparison
  have hen := smooth_energy (Heat.sampling heat hk hs small) hk (h.gaussian p.mass) h.pair h.chart hq
  obtain ⟨γ,hγ,carry⟩ := prescribed (uniform_densities h.spin h.comparison) hx enc ht hq.2.1
    hac hk room hen dense 0
  have hT : T ∈ family p E 0 := Or.inl (Or.inl ⟨s,Nat.zero_le _,enc,ht⟩)
  have hf : ContinuousObservable (fun _ => 0) :=
    ⟨measurable_const,⟨0,fun _ => by simp⟩,fun _ _ _ _ _ => tendsto_const_nhds⟩
  exact gridVector_tight _ _ _ _ _ hf (law_tendsto carry hγ.1 E.property hT heat hk hs room
    small (h.gaussian p.mass) h.pair h.chart hq ht j hf) ε he

theorem ref_error (p : Parameters) (E : Domain) (s n : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) {g : Vec d → ℝ} (hg : Continuous g) {V : Field → ℝ} (hv : Measurable V) :
    (∫ X, (V X - g (lifted E s f j n X))^2 ∂(torusState p n s).toMeasure) =
      ∫ φ, (V (torusField n s φ) - g (gridVector (frontier_compact E) s f j n φ))^2
        ∂(periodic p n s).toMeasure := by
  have hm : Measurable (fun X => (V X - g (lifted E s f j n X))^2) :=
    (hv.sub (hg.measurable.comp (lifted_meas _ _ _ _ _))).pow_const 2
  rw [torusState,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField _ _).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [show lifted E s f j n (torusField n s φ) =
    gridVector (frontier_compact E) s f j n φ from funext (lifted_ref E s f j n φ)]

theorem patch_approx (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (dense : DenseOnSurface (frontier E.val) f) {K : Set Space} (hk : IsCompact K)
    (hs : K ⊆ chart s) (room : frontier E.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (enc : Encloses E.val s)
    (hv : ∀ᶠ n in atTop, Measurable (v n) ∧ ∀ X, |v n X| ≤ 1)
    (est : Varying p D E s f v) : PatchApprox p D E s f v := by
  intro ε he a ha
  obtain ⟨l,j,g,L,hj,bg,hl,hg⟩ := est _ (half_pos he)
  obtain ⟨K',hk',ht⟩ := tight h heat dense hk hs room small hq enc j
    (show 0 < ε/16 by positivity)
  obtain ⟨τ,hτ,g',hg',bg',hu⟩ := select hk' (g ∘ a) (fun _ => bg _) (fun _ => hl _)
    (show 0 < ε/16 by positivity)
  refine ⟨τ,l,j,g',hτ,hj,hg',bg',?_⟩
  filter_upwards [(ha.comp hτ).eventually hv,(ha.comp hτ).eventually hg,hu] with i hi he' hu'
  let n := a (τ i)
  have hc : Continuous (g n) := by
    apply LipschitzWith.continuous (K := L.toNNReal)
    exact LipschitzWith.of_dist_le_mul fun x y =>
      (hl n x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  erw [ref_error p E s n f j hg' hi.1]
  exact transfer_sq (hi.1.comp (measurable_torusField n s)) (fun _ => hi.2 _)
    (gridVector_measurable _ _ _ _ _) hc (bg n) bg' he hk' (ht n) hu' he'

end GridPatch

end QuarticField
end
