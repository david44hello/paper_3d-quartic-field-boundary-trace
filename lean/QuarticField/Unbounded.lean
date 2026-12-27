-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Localized

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace SoftOrder

/-- Remaining localization obligations of Section 9. Each witness is on
actual cut boxes and tests a fixed interior observable. No conditional
independence on the limiting field is contained in these hypotheses. -/
def LocalizedTests (p : Parameters) (K : Specification) : Prop :=
  ∀ b P, Mesh.EndLaw p K b P → ∀ D, Regular D → ∃ γ, SharpTrace D {P} γ ∧
    ∀ (m : ℕ) (f : Fin m → Test) (a : Fin m → ℝ), (∀ i, Orthants.Positive D (f i)) →
      ∀ k, ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
        Nonempty (Witness p P b D γ (Ramp.cylinder f a k) R δ)

variable {p : Parameters} {K : Specification}

theorem endpoint (spin : Inputs.SpinInequalities) (tight : Mesh.Clusters p K)
    (approx : Mesh.InteriorApprox p K) (pred : LocalizedTests p K)
    {b : Bool} {P : State} (hp : Mesh.EndLaw p K b P) : SpatialMarkov P := by
  intro D hd
  obtain ⟨γ,hγ,h⟩ := pred b P hp D hd
  have read := (hγ.2.1 P (mem_singleton _)).2
  refine ⟨γ,hγ,Tests.from_ramps hp.1.1.1 hd.1 hγ.1 read ?_⟩
  intro m f a hf k
  have he := Ramp.admissible_cylinder (fun i => (hf i).2) a k
  have ht := transfer spin tight approx hp he (h m f a hf k)
  cases b
  · exact lower hp.1.1.1 hγ.1 read (he.integrable P) ht
  · exact agreement hp.1.1.1 hγ.1 read (he.integrable P) ht

/-- The complete conclusion of Theorem 9.1, conditional on the open
compactness, approximation and local prediction obligations. -/
theorem unbounded (spin : Inputs.SpinInequalities) (tight : Mesh.Clusters p K)
    (approx : Mesh.InteriorApprox p K) (pred : LocalizedTests p K) :
    UnboundedMarkov p K := by
  have h := Mesh.endpoints spin approx tight
  have hm (lo hi) (e : Endpoints p K lo hi) : SpatialMarkov lo ∧ SpatialMarkov hi :=
    ⟨endpoint spin tight approx pred (b := false) ⟨e.1, fun _ hP => (e.2.2 _ hP).1⟩,
     endpoint spin tight approx pred (b := true) ⟨e.2.1, fun _ hP => (e.2.2 _ hP).2⟩⟩
  exact ⟨h,hm,unique_separated h hm⟩

end SoftOrder

end QuarticField
end
