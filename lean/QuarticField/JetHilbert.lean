-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.JetDual
public import QuarticField.JetPatch

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace
open scoped Classical ENNReal InnerProductSpace

namespace QuarticField

namespace JetHilbert

/-- Change target coordinates in L² using bounded maps in both directions. -/
private def l2Equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    Lp E 2 (volume : Measure Space) ≃L[ℝ] Lp F 2 (volume : Measure Space) :=
  let T := e.toContinuousLinearMap.compLpL 2 (volume : Measure Space)
  let S := e.symm.toContinuousLinearMap.compLpL 2 (volume : Measure Space)
  { toLinearEquiv := { T.toLinearMap with
      invFun := S
      left_inv := by
        intro u
        apply Lp.ext
        filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLp (T u),
          e.toContinuousLinearMap.coeFn_compLp u] with x hx hy
        exact hx.trans ((congrArg e.symm hy).trans (e.symm_apply_apply _))
      right_inv := by
        intro v
        apply Lp.ext
        filter_upwards [e.toContinuousLinearMap.coeFn_compLp (S v),
          e.symm.toContinuousLinearMap.coeFn_compLp v] with x hx hy
        exact hx.trans ((congrArg e hy).trans (e.apply_symm_apply _)) }
    continuous_toFun := T.continuous
    continuous_invFun := S.continuous }

/-- Replace each finite-dimensional target by its Euclidean model and
use the Hilbert direct sum norm in the finite product. -/
private theorem family {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (H ≃L[ℝ] ((i : ι) → Lp (E i) 2 (volume : Measure Space))) := by
  let G (i : ι) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E i)))
  let e (i : ι) : E i ≃L[ℝ] G i :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [G, finrank_euclideanSpace])
  let F (i : ι) : Type := Lp (G i) 2 (volume : Measure Space)
  let T := ContinuousLinearEquiv.piCongrRight (fun i => l2Equiv (e i))
  exact ⟨PiLp 2 F, inferInstance, inferInstance, inferInstance,
    ⟨(PiLp.continuousLinearEquiv 2 ℝ F).trans T.symm⟩⟩

/-- A continuous linear surjection from a Hilbert space onto a Banach
space restricts to an isomorphism on the orthogonal complement of its kernel. -/
private theorem image {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : H →L[ℝ] E) (hs : Function.Surjective T) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : CompleteSpace G), Nonempty (G ≃L[ℝ] E) := by
  let K := LinearMap.ker T.toLinearMap
  have : IsClosed (K : Set H) := T.isClosed_ker
  have : CompleteSpace K := IsClosed.completeSpace_coe
  let S := T.domRestrict Kᗮ
  refine ⟨↥(Kᗮ), inferInstance, inferInstance, inferInstance,
    ⟨ContinuousLinearEquiv.ofBijective S ?_ ?_⟩⟩
  · apply eq_bot_iff.mpr
    intro x hx
    have hxK : x.val ∈ K := hx
    have hz : x.val ∈ (⊥ : Submodule ℝ H) :=
      K.orthogonal_disjoint.le_bot (show x.val ∈ K ⊓ Kᗮ from ⟨hxK, x.property⟩)
    exact Subtype.ext (show x.val = 0 from hz)
  · apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x, rfl⟩ := hs y
    have hx : x ∈ K ⊔ Kᗮ := by rw [K.isCompl_orthogonal.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [map_add, show T u = 0 from hu, zero_add]
    rfl

/-- Riesz representation on the model Hilbert space, followed by
restriction of the resulting functionals. Hahn–Banach gives surjectivity
even for a nonclosed subspace of the original normed space. -/
private theorem dual {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : H ≃L[ℝ] E) (V : Submodule ℝ E) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : CompleteSpace G), Nonempty (G ≃L[ℝ] (V →L[ℝ] ℝ)) := by
  let R : H ≃L[ℝ] (H →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let F := R.trans (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let T : (E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V E ℝ).flip V.subtypeL
  refine image (H := H) (E := V →L[ℝ] ℝ) (T.comp F.toContinuousLinearMap) ?_
  intro f
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq V f
  refine ⟨F.symm g, ?_⟩
  change T (F (F.symm g)) = f
  rw [F.apply_symm_apply]
  exact ContinuousLinearMap.ext hg

end JetHilbert

/-- A Hilbert model of the jet space with its original product norm. -/
theorem jet_hilbert :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (H ≃L[ℝ] Jet) := by
  let (j : Fin 4) : FiniteDimensional ℝ (Space [×j.val]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact JetHilbert.family (fun j : Fin 4 => Space [×j.val]→L[ℝ] ℝ)

/-- A complete real Hilbert space isomorphic to the patch dual.
No closedness assumption on the image of the test jets is required. -/
theorem Patch.dual_hilbert (d : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (H ≃L[ℝ] Patch.Dual d) := by
  obtain ⟨H, g, i, c, ⟨e⟩⟩ := jet_hilbert
  exact JetHilbert.dual e (Patch.space d)

/-- Second countability of the patch dual transports to any such model. -/
theorem Patch.secondCountable_hilbert_model {d : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : H ≃L[ℝ] Patch.Dual d) :
    SecondCountableTopology H := by
  have : SecondCountableTopology (Patch.Dual d) :=
    secondCountable_dual_subspace (Patch.space d)
  exact e.toHomeomorph.secondCountableTopology

end QuarticField
end
