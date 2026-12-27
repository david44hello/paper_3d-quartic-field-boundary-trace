-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace
open scoped Classical ENNReal

namespace QuarticField

namespace JetDual

private theorem comp_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (u : Lp E 2 (volume : Measure Space)) :
    e.symm.toContinuousLinearMap.compLp (e.toContinuousLinearMap.compLp u) = u := by
  apply Lp.ext
  filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLp (e.toContinuousLinearMap.compLp u),
    e.toContinuousLinearMap.coeFn_compLp u] with x hx hy
  rw [hx, hy]
  exact e.symm_apply_apply _

/-- Apply a change of coordinates in the target to each L² representative. -/
private def transport {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    Lp E 2 (volume : Measure Space) ≃L[ℝ] Lp F 2 (volume : Measure Space) :=
  let T := e.toContinuousLinearMap.compLpL 2 (volume : Measure Space)
  let S := e.symm.toContinuousLinearMap.compLpL 2 (volume : Measure Space)
  { toLinearEquiv := { T.toLinearMap with
      invFun := S
      left_inv := comp_inverse e
      right_inv := comp_inverse e.symm }
    continuous_toFun := T.continuous
    continuous_invFun := S.continuous }

private theorem dual_of_hilbert {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : E ≃L[ℝ] H) : SecondCountableTopology (E →L[ℝ] ℝ) := by
  let : SecondCountableTopology H := e.symm.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (H →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ H).toHomeomorph.symm.secondCountableTopology
  exact (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph.secondCountableTopology

/-- Change the finite-dimensional targets to Euclidean spaces and put
the Hilbert product norm on the finite family of L² spaces. -/
private theorem dual_family {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [SecondCountableTopology ((i : ι) → Lp (E i) 2 (volume : Measure Space))] :
    SecondCountableTopology (((i : ι) → Lp (E i) 2 (volume : Measure Space)) →L[ℝ] ℝ) := by
  let G (i : ι) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E i)))
  let e (i : ι) : E i ≃L[ℝ] G i :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [G, finrank_euclideanSpace])
  let H (i : ι) : Type := Lp (G i) 2 (volume : Measure Space)
  let T := ContinuousLinearEquiv.piCongrRight (fun i => transport (e i))
  let U := (PiLp.continuousLinearEquiv 2 ℝ H).symm
  exact dual_of_hilbert (T.trans U)

private theorem metric_second (X : Type) [MetricSpace X] [SeparableSpace X] :
    SecondCountableTopology X :=
  UniformSpace.secondCountable_of_separable X

private theorem dual_submodule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology (E →L[ℝ] ℝ)] (V : Submodule ℝ E) :
    SecondCountableTopology (V →L[ℝ] ℝ) := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V E ℝ).flip V.subtypeL
  have hs : Function.Surjective T := by
    intro f
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq V f
    exact ⟨g, ContinuousLinearMap.ext hg⟩
  let := hs.denseRange.separableSpace T.continuous
  exact metric_second (V →L[ℝ] ℝ)

end JetDual

/-- The strong dual for the original jet norm is second countable. -/
theorem secondCountable_dual_jet : SecondCountableTopology (Jet →L[ℝ] ℝ) := by
  let : SecondCountableTopology Jet := Coordinates.secondCountable_jet
  let (j : Fin 4) : FiniteDimensional ℝ (Space [×j.val]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact JetDual.dual_family (fun j : Fin 4 => Space [×j.val]→L[ℝ] ℝ)

/-- Restriction of functionals is continuous and onto by Hahn–Banach.
The jet subspace need not be closed. -/
theorem secondCountable_dual_subspace (V : Submodule ℝ Jet) :
    SecondCountableTopology (V →L[ℝ] ℝ) := by
  let := secondCountable_dual_jet
  exact JetDual.dual_submodule V

end QuarticField
end
