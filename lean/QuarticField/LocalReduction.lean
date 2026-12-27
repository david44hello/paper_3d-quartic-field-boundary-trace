-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalizedSurface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open GridSurface PinGradient CorePatch Threshold ExtremeScreen
variable {p : Parameters} {D : Set Space} {E : Domain} {s R d : ℕ}
  {f : ℕ → Test} {F : Field → ℝ} {b : Bool} {v : ℕ → Field → ℝ}

theorem sensitive_restrict (E : Domain) (s R n : ℕ) {C : ℝ}
    (h : Sensitive E s R C n F) (M : ℕ) (hc : C ≤ M) :
    Sensitive E s R M n F := by
  obtain ⟨G,hg,hl,he⟩ := h
  refine ⟨G,hg,?_,he⟩
  intro x i t
  refine (hl x i t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  unfold FixedPinsResponse.pinCost
  split
  · exact mul_le_mul_of_nonneg_right hc (masses_nonneg _ _ _ _)
  · exact le_rfl

/-- A finite observation estimate at one mesh. Quantifying over pin
functions after the Lipschitz constant makes the spatial list uniform
over the entire class of predictors. -/
def FiniteBound (p : Parameters) (E : Domain) (s R M n : ℕ)
    (u : Fin d → Test) (L : ℝ) : Prop :=
  let m := masses (frontier E.val) s n
  ∀ G : (Fixed m → ℝ) → ℝ, (∀ y, |G y| ≤ 1) →
    CoordLip G (FixedPinsResponse.pinCost (cube n R) m M) →
    ∃ g : Denoise.Vec d → ℝ, (∀ z, |g z| ≤ 1) ∧
      (∀ x y, dist (g x) (g y) ≤ L * dist x y) ∧
      (∫ φ, (G (fun i => φ i.val) -
        g (fun i => Infrared.smear (smears (frontier_compact E.property) s (u i) n) φ))^2
        ∂(periodic p n s).toMeasure) ≤ 1/((M:ℝ)+1)

theorem admits {M : ℕ} {u : Fin d → Test} {L : ℝ}
    (supp : ∀ i, tsupport (u i) ⊆ Metric.ball 0 ((R:ℝ)+6))
    (bound : ∀ᶠ n in atTop, FiniteBound p E s R M n u L) :
    Admits p E s R M u := by
  refine ⟨supp,fun C _ hC v hv => ?_⟩
  let A (n) := FiniteBound p E s R M n u L ∧ Sensitive E s R C n (v n)
  have step (n) : ∃ g : Denoise.Vec d → ℝ, (∀ z, |g z| ≤ 1) ∧
      (∀ x y, dist (g x) (g y) ≤ max L 0 * dist x y) ∧
      (A n → (∫ φ, (v n (torusField n s φ) -
        g (fun i => Infrared.smear (smears (frontier_compact E.property) s (u i) n) φ))^2
        ∂(periodic p n s).toMeasure) ≤ 1/((M:ℝ)+1)) := by
    by_cases hn : A n
    · obtain ⟨G,hg,hl,he⟩ := sensitive_restrict E s R n hn.2 M hC
      obtain ⟨g,hb,lip,loss⟩ := hn.1 G hg hl
      refine ⟨g,hb,fun x y => (lip x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),fun _ => ?_⟩
      simp_rw [he]
      exact loss
    · exact ⟨fun _ => 0,fun _ => by simp,fun x y => by
        rw [dist_self]
        exact mul_nonneg (le_max_right _ _) dist_nonneg,fun h => (hn h).elim⟩
  choose g hb hl hg using step
  exact ⟨g,max L 0,hb,hl,(bound.and hv).mono hg⟩

def OnMeshes (p : Parameters) : Prop :=
  ∀ E : Domain, ∀ R : ℕ, 0 < R → (frontier E.val).Nonempty →
    ∀ᶠ t in atTop, ∀ M : ℕ, ∃ (d : ℕ) (u : Fin d → Test) (L : ℝ),
      (∀ i, tsupport (u i) ⊆ Metric.ball 0 ((R:ℝ)+6)) ∧
      ∀ᶠ n in atTop, FiniteBound p E (refIndex t) R M n u L

theorem of_meshes (single : OnMeshes p) : LocalAverages p := by
  intro E R hR hne
  filter_upwards [single E R hR hne] with t ht
  intro M
  obtain ⟨d,u,L,hU,h⟩ := ht M
  exact ⟨d,u,admits hU h⟩

end GridPatch

end QuarticField
end
