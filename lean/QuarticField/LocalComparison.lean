-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Buffered

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Buffered
open Split

theorem uniform_cost (p : Parameters) (spin : Inputs.SpinInequalities) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] (W : Window n I),
      Cut.Cost (W.full p) (mesh n) c := by
  obtain ⟨C,hC,hb⟩ := Cut.bare_lower p Free.green_bounds
  have hl := p.positive
  refine ⟨Cut.rate p.coupling C, Cut.rate_pos hl C, ?_⟩
  have ht : Tendsto (fun n => 8*(1+C)*mesh n) atTop (𝓝 0) := by
    simpa using Cut.mesh_small.const_mul (8*(1+C))
  filter_upwards [hb, Cut.mesh_small.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hl)] with n hb' ha1 hs
  intro I _ W
  have ha := mesh_pos n
  have comp := spin.finite I W.J _ _ (p.bare n) ha hl W.symm W.nn
  exact ⟨Cut.site_tail ha ha1.le hl hC hb' hs.le W.symm W.nn W.degree comp W.cap,
    fun S => ⟨Cut.admitted_pos ha hl _ _ _ S,
      Cut.many_sites ha ha1.le hl hC hb' hs.le W.symm W.nn W.degree comp W.cap S,
      fun B _ => Cut.cut_cost ha ha1.le hl hC hb' hs.le W.symm W.nn W.degree comp W.cap S B⟩⟩

variable {n : ℕ} {I V : Type} [Fintype I] [Fintype V]

theorem Window.error (W : Window n I) (p : Parameters) {c : ℝ}
    (h : Cut.Cost (W.full p) (mesh n) c)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ 1) :
    |(∫ φ, F φ ∂W.full p) - ∫ φ, F φ ∂W.localCut p| ≤
      4 * W.S.card * Real.exp (-c / Real.sqrt (mesh n)) := by
  have := W.prob p
  have := W.local_prob p
  have he := h.2 W.S
  have hp : 0 < W.full p (Cut.admitted (mesh n) W.S) := pos_of_ne_zero fun heq =>
    he.1.ne' ((measureReal_eq_zero_iff (by finiteness)).mpr heq)
  have hu := PinOrder.condition_error (W.full p) (W.localCut p) (Cut.measurable_admitted _ _)
    hp rfl F hf hb
  linarith only [hu,he.2.1]

/-- Compare cut expectations by averaging the bound for deterministic
exterior values. The two enclosing spaces may have unrelated sizes. -/
theorem average (p : Parameters) (W : Window n I) (Z : Window n V) {C : ℝ}
    {F : (I → ℝ) → ℝ} {G : (V → ℝ) → ℝ}
    (hf : Measurable F) (hg : Measurable G)
    (hb : ∀ φ, |F φ| ≤ 1) (hu : ∀ ψ, |G ψ| ≤ 1)
    (h : ∀ y ∈ W.outer, ∀ z ∈ Z.outer, W.given p F y ≤ C * Z.given p G z) :
    (∫ φ, F φ ∂W.localCut p) ≤ C * ∫ ψ, G ψ ∂Z.localCut p := by
  have := W.local_prob p
  have := Z.local_prob p
  rw [W.replaces p hf hb, Z.replaces p hg hu]
  have ht : ∀ᵐ φ ∂W.localCut p,
      W.given p F (right W.A φ) ≤ C * ∫ ψ, Z.given p G (right Z.A ψ) ∂Z.localCut p := by
    filter_upwards [W.boundary_good p] with φ hφ
    have hl : ∀ᵐ ψ ∂Z.localCut p,
        W.given p F (right W.A φ) ≤ C * Z.given p G (right Z.A ψ) :=
      (Z.boundary_good p).mono fun ψ hψ => h _ hφ _ hψ
    have hh := integral_mono_ae (integrable_const _) ((Z.given_integrable p hg hu).const_mul C) hl
    simpa only [integral_const, probReal_univ, one_smul, integral_const_mul] using hh
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (W.given_integrable p hf hb) (integrable_const _) ht

/-- Transfer from a cut comparison to uncut enclosing laws. The only
cardinalities are those of the two buffered sets, even if the ambient
cardinalities grow arbitrarily quickly. -/
theorem uncut (p : Parameters) (spin : Inputs.SpinInequalities) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (I V : Type) [Fintype I] [Fintype V]
      (W : Window n I) (Z : Window n V) (C : ℝ), 0 ≤ C →
      ∀ (F : (I → ℝ) → ℝ) (G : (V → ℝ) → ℝ), Measurable F → Measurable G →
      (∀ φ, |F φ| ≤ 1) → (∀ ψ, |G ψ| ≤ 1) →
      (∀ y ∈ W.outer, ∀ z ∈ Z.outer, W.given p F y ≤ C * Z.given p G z) →
      (∫ φ, F φ ∂W.full p) ≤ C * (∫ ψ, G ψ ∂Z.full p) +
        4 * ((W.S.card : ℝ) + C * Z.S.card) * Real.exp (-c / Real.sqrt (mesh n)) := by
  obtain ⟨c,hc,h⟩ := uniform_cost p spin
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro I V _ _ W Z C hC F G hf hg hb hu h
  have hx := (abs_le.mp (W.error p (hn I W) hf hb)).2
  have hy := (abs_le.mp (Z.error p (hn V Z) hg hu)).1
  linarith only [hx, mul_le_mul_of_nonneg_left hy hC, average p W Z hf hg hb hu h]

end Buffered

end QuarticField
end
