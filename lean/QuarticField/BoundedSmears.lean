-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceProbability

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology BoundedContinuousFunction
namespace QuarticField.GridSurface
open Infrared CommonTrace

variable {p : Parameters} {s d : ℕ} {D : Domain} {K U W : Set Space} {Q T : State}
  {f : ℕ → Test} {γ : TraceMap} {b : Space → ℝ} {Y : Field → ℝ}

/-- The unnormalized surface observation evaluated directly on a spin configuration. -/
def layerSmear (D : Domain) (s : ℕ) (b : Space → ℝ) (n : ℕ) :=
  smear (weights (frontier_compact D.property) s b n)

theorem layerSmear_measurable (D : Domain) (s : ℕ) (b : Space → ℝ) (n : ℕ) :
    Measurable (layerSmear D s b n) := by
  unfold layerSmear smear
  fun_prop

/-- One random variable agrees in probability with smooth evaluations
from either side, which also approximate the lattice observation. -/
structure Realizes (p : Parameters) (s : ℕ) (D : Domain) (T : State)
    (b : Space → ℝ) (Y : Field → ℝ) : Prop where
  measurable : Measurable Y
  tests : ∀ U, U = D.val ∨ U = exterior D.val →
    ∀ W, IsOpen W → frontier D.val ⊆ W → ∃ u : ℕ → Test,
      (∀ r, u r ∈ regionTests (U ∩ W)) ∧
      TendstoInMeasure T.toMeasure (fun r X => X (u r)) atTop Y ∧
      ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
        (torusState p n s).toMeasure.real {X |
          a < |read (frontier_compact D.property) s b n X - X (u r)|} ≤ ε

/-- Extend a prescribed trace. Choose each reader once, before choosing a
side, a neighborhood, a finite list, or any joint test. -/
theorem TraceSetup.extend (h : TraceSetup p s D K Q T)
    {family : Set State} (hT : T ∈ family) (hm : Measurable γ)
    (carry : Carries D.val family f γ) (dense : DenseOnSurface (frontier D.val) f) :
    ∃ ψ : (Space → ℝ) → Trace → ℝ, ∀ b, Datum (frontier D.val) b →
      Measurable (ψ b) ∧ Realizes p s D T b (ψ b ∘ γ) := by
  choose! ψ hψ hu using fun b (hb : Datum (frontier D.val) b) => h.approximate hT hm carry dense hb
  exact ⟨ψ,fun b hb => ⟨hψ b hb,(hψ b hb).comp hm,hu b hb⟩⟩

/-- The probability comparison on the original spin spaces. -/
theorem Realizes.smooth (h : Realizes p s D T b Y)
    (hu : U = D.val ∨ U = exterior D.val) (ho : IsOpen W) (hw : frontier D.val ⊆ W) :
    ∃ u : ℕ → Test, (∀ r, u r ∈ regionTests (U ∩ W)) ∧
      TendstoInMeasure T.toMeasure (fun r X => X (u r)) atTop Y ∧
      ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
        (periodic p n s).toMeasure.real {φ |
          a < |layerSmear D s b n φ - torusField n s φ (u r)|} ≤ ε := by
  obtain ⟨u,hs,hl,hp⟩ := h.tests U hu W ho hw
  refine ⟨u,hs,hl,fun a ha ε he => ?_⟩
  filter_upwards [hp a ha ε he] with r hr
  filter_upwards [hr] with n hn
  have hm : MeasurableSet {X | a < |read (frontier_compact D.property) s b n X - X (u r)|} :=
    measurableSet_lt measurable_const ((read_measurable _ _ _ _).sub (measurable_pi_apply _)).abs
  rw [measureReal_def,torusState,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_torusField _ _) hm] at hn
  simpa only [measureReal_def,preimage_ofPred_eq,read_torus,layerSmear] using hn

section Finite
variable {g : Fin d → Space → ℝ} {Z : Field → Fin d → ℝ}

theorem bounded_approximated (h : ∀ i, Realizes p s D T (g i) (fun X => Z X i))
    (hu : U = D.val ∨ U = exterior D.val) (ho : IsOpen W) (hw : frontier D.val ⊆ W) :
    ∃ u : ℕ → Fin d → Test, (∀ r i, u r i ∈ regionTests (U ∩ W)) ∧
      JointTrace.Approximated (fun n => torusState p n s) T
        (fun n X i => read (frontier_compact D.property) s (g i) n X) Z u := by
  choose u hs hl hd using fun i => (h i).tests U hu W ho hw
  exact ⟨fun r i => u i r,fun r i => hs i r,
    fun n => (Measurable.of_eval fun i => read_measurable _ _ _ _).aemeasurable,
    (Measurable.of_eval fun i => (h i).measurable).aemeasurable,hd,hl⟩

private theorem integral_read (p : Parameters) (D : Domain) (s : ℕ)
    (g : Fin d → Space → ℝ) (n : ℕ) {H : Field → (Fin d → ℝ) → ℝ}
    (hm : Measurable (Function.uncurry H)) :
    (∫ X, H X (fun i => read (frontier_compact D.property) s (g i) n X)
      ∂(torusState p n s).toMeasure) =
    ∫ φ, H (torusField n s φ) (fun i => layerSmear D s (g i) n φ) ∂(periodic p n s).toMeasure := by
  have hZ : Measurable (fun X i => read (frontier_compact D.property) s (g i) n X) :=
    Measurable.of_eval fun i => read_measurable _ _ _ _
  have hv : Measurable (fun X => H X (fun i => read (frontier_compact D.property) s (g i) n X)) :=
    hm.comp (measurable_id.prodMk hZ)
  rw [torusState,ProbabilityMeasure.toMeasure_map,integral_map
    (measurable_torusField _ _).aemeasurable hv.aestronglyMeasurable]
  simp only [read_torus,layerSmear]

/-- Joint convergence for bounded surface observations with the bulk field. -/
theorem bounded_joint (ht : Reference p s T) (h : ∀ i, Realizes p s D T (g i) (fun X => Z X i))
    {H : Field → (Fin d → ℝ) → ℝ} (hH : JointTrace.JointObservable H)
    (hu : ∀ R ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ X z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
      dist z w ≤ δ → |H X z - H X w| ≤ ε) :
    Tendsto (fun n => ∫ φ, H (torusField n s φ) (fun i => layerSmear D s (g i) n φ)
      ∂(periodic p n s).toMeasure) atTop (𝓝 (∫ X, H X (Z X) ∂T.toMeasure)) := by
  obtain ⟨_,_,ha⟩ := bounded_approximated h (Or.inl rfl) isOpen_univ (subset_univ _)
  exact (JointTrace.joint ht.2 ha hH hu).congr' (Eventually.of_forall fun n =>
    integral_read p D s g n hH.measurable)

theorem bounded_product (ht : Reference p s T) (h : ∀ i, Realizes p s D T (g i) (fun X => Z X i))
    {F : Field → ℝ} (hf : ContinuousObservable F) {G : (Fin d → ℝ) → ℝ}
    (hg : Continuous G) {M : ℝ} (hb : ∀ z, |G z| ≤ M) :
    Tendsto (fun n => ∫ φ, F (torusField n s φ) * G (fun i => layerSmear D s (g i) n φ)
      ∂(periodic p n s).toMeasure) atTop (𝓝 (∫ X, F X * G (Z X) ∂T.toMeasure)) := by
  obtain ⟨_,_,ha⟩ := bounded_approximated h (Or.inl rfl) isOpen_univ (subset_univ _)
  exact (JointTrace.product ht.2 ha hf hg hb).congr' (Eventually.of_forall fun n =>
    integral_read (H := fun X z => F X * G z) p D s g n
      ((hf.1.comp measurable_fst).mul (hg.measurable.comp measurable_snd)))

end Finite

theorem Realizes.weak (h : Realizes p s D T b Y) (ht : Reference p s T) :
    Tendsto (fun n => (periodic p n s).map (layerSmear D s b n)) atTop (𝓝 (T.map Y)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h1 : ContinuousObservable (fun _ => 1) :=
    ⟨measurable_const,⟨1,fun _ => by simp⟩,fun _ _ _ _ _ => tendsto_const_nhds⟩
  have hg : Continuous (fun z : Fin 1 → ℝ => g (z 0)) := g.continuous.comp (continuous_apply 0)
  have lim := bounded_product (g := fun _ : Fin 1 => b) (Z := fun X _ => Y X) ht
    (fun _ => h) h1 hg (M := ‖g‖) (fun z => by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (z 0))
  simp only [one_mul] at lim
  rw [ProbabilityMeasure.toMeasure_map, integral_map h.measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map,integral_map (layerSmear_measurable _ _ _ _).aemeasurable
    g.continuous.aestronglyMeasurable]

end QuarticField.GridSurface
end
