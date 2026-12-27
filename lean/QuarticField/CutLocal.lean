-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CutExhaustion
public import QuarticField.LocalSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Recenter
open CommonTrace RecoverSpin BoxSampling

variable {p : Parameters} {W V : Set Space} {s n : ℕ} {D : Finset Site}

/-- When only the values on actual fields are known to be in the unit
interval, clip the factor on the rest of the observation space. -/
private theorem factor_unit {F : Field → ℝ} (hf : Measurable[regionSigma W] F)
    (hb : ∀ X, F X ∈ Icc 0 1) :
    ∃ g : Inside W → ℝ, Measurable g ∧ (∀ u, g u ∈ Icc 0 1) ∧
      ∀ X, F X = g (observe W X) := by
  obtain ⟨g, hg, he⟩ := Measurable.exists_eq_measurable_comp (f := observe W) hf
  refine ⟨fun u => max 0 (min 1 (g u)), measurable_const.max (measurable_const.min hg),
    fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  intro X
  have eq : F X = g (observe W X) := congrFun he X
  dsimp only
  rw [← eq, min_eq_right (hb X).2, max_eq_right (hb X).1]

/-- Arbitrary tests measurable in the region sigma algebra, allowed
to vary with both the mesh and the large box. -/
theorem paired_cut_field (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ) (B : ℕ → Finset Site) (P : ℕ → State),
      Exhausts a B → (∀ j, CutMixture p (a j) (B j) (P j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ F : Field → ℝ,
        Measurable[regionSigma W] F → (∀ X, F X ∈ Icc 0 1) →
        Within C ε (expectation (P j) F) (expectation (torusState p (a j) s) F) := by
  obtain ⟨C, hC, h⟩ := paired_cut spin fixed hs
  refine ⟨C, hC, fun a B P ha hp ε he => ?_⟩
  filter_upwards [h a B P ha hp ε he] with j hj F hf hb
  obtain ⟨g, hg, bg, eq⟩ := factor_unit hf hb
  rw [funext eq]
  exact hj g hg bg

/-- A slightly larger open region fits in the very same chart. This
provides room for one-site tests even at the boundary of W. -/
private theorem enlarge (hs : Encloses W s) :
    ∃ V : Set Space, IsOpen V ∧ closure W ⊆ V ∧ Encloses V s := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨r, hr, hv⟩ := exists_lt_subset_ball isClosed_closure hz
  exact ⟨Metric.ball z r, Metric.isOpen_ball, hv, z,
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr)⟩

/-- Read a vector on the finite set D. Coordinates outside the observation
region can take arbitrary values because the test ignores them. -/
def siteRead (n : ℕ) (D : Finset Site) (V : Set Space) (u : Inside V) (i : ↥D) :=
  reading V (spinTest n i.val) u / mesh n ^ 3

theorem siteRead_measurable (n : ℕ) (D : Finset Site) (V : Set Space) :
    Measurable (siteRead n D V) :=
  Measurable.of_eval fun i => (measurable_reading V (spinTest n i.val)).div_const _

private theorem site_box (μ : ProbabilityMeasure (↥D → ℝ))
    {G : (↥D → ℝ) → ℝ} (hg : Comparison.LocalTest n D W G)
    (room : ∀ x, point n x ∈ closure W → spinTest n x ∈ regionTests V) :
    E V (G ∘ siteRead n D V) (μ.map (boxField n D)) = ∫ φ, G φ ∂μ.toMeasure := by
  have hm : Measurable (fun X => (G ∘ siteRead n D V) (observe V X)) :=
    (hg.1.comp (siteRead_measurable n D V)).comp (measurable_observe V)
  rw [E, ProbabilityMeasure.toMeasure_map, integral_map (measurable_boxField n D).aemeasurable
    hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun φ => hg.2.2 _ _ ?_)
  intro i hi
  rw [siteRead, reading_observe (room i.val (subset_closure hi))]
  exact one_site_box i φ

private theorem site_torus (p : Parameters) (s : ℕ) {G : (↥D → ℝ) → ℝ}
    (hg : Comparison.LocalTest n D W G)
    (room : ∀ x, point n x ∈ closure W → spinTest n x ∈ regionTests V) :
    E V (G ∘ siteRead n D V) (torusState p n s) =
      ∫ φ, G (fun i => φ (Critical.wrap n s i.val)) ∂(periodic p n s).toMeasure := by
  have hm : Measurable (fun X => (G ∘ siteRead n D V) (observe V X)) :=
    (hg.1.comp (siteRead_measurable n D V)).comp (measurable_observe V)
  rw [E, torusState, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_torusField n s).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun φ => hg.2.2 _ _ ?_)
  intro i hi
  rw [siteRead, reading_observe (room i.val (subset_closure hi))]
  exact one_site i.val φ

/-- Equation (local) for all unit-bounded nonnegative measurable functions
of the lattice spins located in W. The fixed torus uses the periodic lift
of each tested site. D need only contain one fixed buffered cube. -/
theorem uniform_cut_sites (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ D : Finset Site, (∀ x, ‖point n x‖ ≤ (R : ℝ) + 1 → x ∈ D) →
      ∀ μ : ProbabilityMeasure (↥D → ℝ), CutMixture p n D (μ.map (boxField n D)) →
      ∀ G, Comparison.LocalTest n D W G →
        Within C ε (∫ φ, G φ ∂μ.toMeasure)
          (∫ φ, G (fun i => φ (Critical.wrap n s i.val)) ∂(periodic p n s).toMeasure) := by
  obtain ⟨V, ho, hw, hv⟩ := enlarge hs
  have hk : IsCompact (closure W) := by
    obtain ⟨z, hz⟩ := hs
    exact (Metric.isBounded_ball.subset (subset_closure.trans hz)).isCompact_closure
  obtain ⟨C, hC, R, hR, h⟩ := uniform_boxes spin fixed hv
  refine ⟨C, hC, R, hR, fun ε he => ?_⟩
  filter_upwards [h ε he, CommonTrace.inside hk ho hw] with n hn hroom
  intro D hD μ hμ G hg
  have e := hn D hD true _ hμ (G ∘ siteRead n D V)
    (hg.1.comp (siteRead_measurable _ _ _)) (fun _ => hg.2.1 _)
  rwa [site_box μ hg hroom, site_torus p s hg hroom] at e

/-- The direct deterministic-pin specialization on any exhausting sequence.
The pins need not be constant, nor fixed as the mesh varies. -/
theorem paired_cut_pins (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (hs : Encloses W s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℕ) (B : ℕ → Finset Site) (η : ∀ j, Pins (B j)),
      Exhausts a B → (∀ j, admissible (a j) (η j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ G, Comparison.LocalTest (a j) (B j) W G →
        Within C ε (∫ φ, G φ ∂(cutPinned p (a j) (B j) (η j)).toMeasure)
          (∫ φ, G (fun i => φ (Critical.wrap (a j) s i.val))
            ∂(periodic p (a j) s).toMeasure) := by
  obtain ⟨C, hC, R, _, h⟩ := uniform_cut_sites spin fixed hs
  refine ⟨C, hC, fun a B η ha hη ε he => ?_⟩
  filter_upwards [ha.1.eventually (h ε he), ha.2.2 ((R : ℝ) + 1)] with j hj hd
  exact hj _ hd (cutPinned p (a j) (B j) (η j))
    (deterministic true p (a j) (B j) (η j) (hη j))

end QuarticField.Recenter
end
