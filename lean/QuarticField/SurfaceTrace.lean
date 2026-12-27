-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceVersions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridSurface
open Infrared SharpEnergy CommonTrace

variable {S : Set Space} {b c : Space → ℝ} {f : ℕ → Test} {B : ℝ}
  {p : Parameters} {s : ℕ} {D : Domain} {K : Set Space} {Q T : State}

theorem relative_datum (hS : IsCompact S) (hm : Measurable (S.domRestrict b))
    (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B)
    (hc : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) :
    ∃ c, EqOn c b S ∧ Datum S c := by
  let c := fun x => if hx : x ∈ S then S.domRestrict b ⟨x,hx⟩ else 0
  have he : EqOn c b S := fun x hx => by simp only [c,dite_eq_left hx]; rfl
  refine ⟨c,he,hm.dite (show Measurable (fun _ : ↥(Sᶜ) => (0:ℝ)) from measurable_const) hS.measurableSet,
    ⟨B,hB,fun x hx => by rw [he hx]; exact hb x hx⟩,?_⟩
  filter_upwards [hc,AreaSplit.ae_surface hS] with x h hx
  exact h.congr (fun _ hy => he hy) (he hx)

theorem weights_eq_on (hS : IsCompact S) (s : ℕ) (he : EqOn c b S) :
    weights hS s c = weights hS s b := by
  funext n i
  by_cases hi : i ∈ active n s S
  · rw [weights,weights,he (projection_spec hS hi).1]
  · simp [weights,masses_inactive hi]

/-- The supplied function need only be measurable on the frontier.
Its values off the surface have no effect, even before passage to the limit. -/
theorem TraceSetup.surface_trace (h : TraceSetup p s D K Q T)
    {family : Set State} {γ : TraceMap} (hT : T ∈ family) (hγ : Measurable γ)
    (carry : Carries D.val family f γ) (dense : DenseOnSurface (frontier D.val) f)
    (hm : Measurable ((frontier D.val).domRestrict b)) (hB : 0 ≤ B)
    (hb : ∀ x ∈ frontier D.val, |b x| ≤ B)
    (hc : ∀ᵐ x ∂surfaceMeasure (frontier D.val), ContinuousWithinAt b (frontier D.val) x) :
    (∃ j : ℕ → ℕ, Tendsto (fun r => eLpNorm (b - ⇑(f (j r))) 2
      (surfaceMeasure (frontier D.val))) atTop (𝓝 0)) ∧
    ∃ ψ : Trace → ℝ, Measurable ψ ∧ Realizes p s D T b (ψ ∘ γ) ∧
      Tendsto (fun n => (periodic p n s).map (layerSmear D s b n)) atTop
        (𝓝 (T.map (ψ ∘ γ))) := by
  have hS := frontier_compact D.property
  obtain ⟨c,he,hd⟩ := relative_datum hS hm hB hb hc
  constructor
  · obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth D.property
    obtain ⟨j,_,_,hl⟩ := dense_l2 hS area dense hB (b := c)
      (fun x hx => by rw [he hx]; exact hb x hx) hd.measurable hd.cont
    refine ⟨j,hl.congr' (Eventually.of_forall fun r => eLpNorm_congr_ae ?_)⟩
    filter_upwards [AreaSplit.ae_surface hS] with x hx
    simp only [Pi.sub_apply,he hx]
  · obtain ⟨ψ,hψ,hu⟩ := h.approximate hT hγ carry dense hd
    unfold read at hu
    rw [weights_eq_on hS s he] at hu
    have hy : Realizes p s D T b (ψ ∘ γ) := ⟨hψ.comp hγ,hu⟩
    exact ⟨ψ,hψ,hy,hy.weak h.tilted⟩

end QuarticField.GridSurface
end
