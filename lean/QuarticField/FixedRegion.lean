-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedDistance

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Buffered
open Comparison
variable {p : Parameters} {n : ℕ} {B : Finset Site} {K W : Set Space}

abbrev BlockLaw (B : Finset Site) := ProbabilityMeasure (↥B → ℝ)

/-- Random enclosing volumes and boundary data. Only a representation
of the expectation of the test in question is needed. -/
def Mixed (p : Parameters) (n : ℕ) (B : Finset Site) (P : BlockLaw B) : Prop :=
  ∀ F : (↥B → ℝ) → ℝ, Measurable F → (∀ x, F x ∈ Icc 0 1) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω) (q : Ω → BlockLaw B),
      (∀ᵐ i ∂ν.toMeasure, Enclosed p n B (q i)) ∧
      Integrable (fun i => ∫ φ, F φ ∂(q i).toMeasure) ν.toMeasure ∧
      (∫ φ, F φ ∂P.toMeasure) = ∫ i, ∫ φ, F φ ∂(q i).toMeasure ∂ν.toMeasure

theorem Enclosed.mixed {P : BlockLaw B} (hp : Enclosed p n B P) : Mixed p n B P := by
  intro F _ _
  let ν : ProbabilityMeasure Unit := ⟨Measure.dirac (),inferInstance⟩
  exact ⟨Unit,inferInstance,ν,fun _ => P,ae_of_all _ (fun _ => hp),integrable_const _,by simp⟩

theorem Mixed.compare {P Q : BlockLaw B} (hp : Mixed p n B P) (hq : Mixed p n B Q)
    {F : (↥B → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Icc 0 1) {C ε : ℝ}
    (h : ∀ P Q : BlockLaw B, Enclosed p n B P → Enclosed p n B Q →
      (∫ φ, F φ ∂P.toMeasure) ≤ C * (∫ φ, F φ ∂Q.toMeasure) + ε) :
    (∫ φ, F φ ∂P.toMeasure) ≤ C * (∫ φ, F φ ∂Q.toMeasure) + ε := by
  obtain ⟨I,mi,μ,a,ha,hi,he⟩ := hp F hf hb
  obtain ⟨V,mv,ν,b,hb,hj,hf⟩ := hq F hf hb
  rw [he,hf]
  have hu : ∀ᵐ i ∂μ.toMeasure,
      (∫ φ, F φ ∂(a i).toMeasure) ≤ C * (∫ j, ∫ φ, F φ ∂(b j).toMeasure ∂ν.toMeasure) + ε := by
    filter_upwards [ha] with i hi'
    have ht := integral_mono_ae (integrable_const (∫ φ, F φ ∂(a i).toMeasure))
      ((hj.const_mul C).add (integrable_const ε)) (hb.mono fun j hj' => h _ _ hi' hj')
    simp only [Pi.add_apply] at ht
    rw [integral_const, probReal_univ, one_smul,
      integral_add (hj.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at ht
    exact ht
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi (integrable_const _) hu

theorem fixed_marginal (p : Parameters) (spin : Inputs.SpinInequalities) (h : FixedDistance p)
    (hk : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ B : Finset Site,
    B.card ≤ (cube n R).card → (∀ z, point n z ∈ W → z ∈ B) →
    ∀ P Q : BlockLaw B, Mixed p n B P → Mixed p n B Q →
    ∀ F, LocalTest n B K F →
      (∫ φ, F φ ∂P.toMeasure) ≤ C * (∫ φ, F φ ∂Q.toMeasure) + ε := by
  obtain ⟨C,hC,hpin⟩ := h.pins hk ho hs
  refine ⟨C,hC,fun ε he => ?_⟩
  filter_upwards [hpin,fixed_region p spin R hC he] with n hn hu
  intro B hcard hB P Q hp hq F hf
  refine hp.compare hq hf.1 hf.2.1 ?_
  intro P Q hP hQ
  obtain ⟨I,fi,X,f,hx,hf',ep,ha⟩ := hP
  obtain ⟨V,fv,Y,g,hy,hg',eq,hb⟩ := hQ
  have hbound (x) : |F x| ≤ 1 := (abs_of_nonneg (hf.2.1 x).1).trans_le (hf.2.1 x).2
  rw [ep,eq,integral_map hf'.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hg'.aemeasurable hf.1.aestronglyMeasurable]
  refine hu I V X Y (hx.trans (Nat.mul_le_mul_left _ hcard))
    (hy.trans (Nat.mul_le_mul_left _ hcard)) (F ∘ f) (F ∘ g) (hf.1.comp hf') (hf.1.comp hg')
    (fun x => hbound _) (fun x => hbound _) ?_
  intro x hh y hh'
  obtain ⟨η,hη,ex⟩ := ha x hh
  obtain ⟨ζ,hζ,ey⟩ := hb y hh'
  rw [ex,ey]
  exact hn B hB F hf η ζ hη hζ

theorem bounded_size (hb : Bornology.IsBounded W) :
    ∃ R : ℕ, ∀ n : ℕ, ∀ B : Finset Site, (∀ z ∈ B, point n z ∈ W) →
      B.card ≤ (cube n R).card := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall 0
  obtain ⟨R,hR⟩ := exists_nat_gt (max 0 r)
  have hpos : 0 < R := by exact_mod_cast (le_max_left 0 r).trans_lt hR
  refine ⟨R, fun n B h => Finset.card_le_card fun z hz => (mem_cube hpos z).mpr ?_⟩
  have hx := hr (h z hz)
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  exact hx.trans_lt ((le_max_right _ _).trans_lt hR)

/-- The uncut comparison for any two mixed local views. Only the
chosen intermediate box enters the uniform mesh error. -/
theorem local_comparison (p : Parameters) (spin : Inputs.SpinInequalities) (h : FixedDistance p)
    (hk : Bornology.IsBounded K) (ho : IsOpen W) (hb : Bornology.IsBounded W)
    (hs : closure K ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ B : Finset Site,
    (∀ z, z ∈ B ↔ point n z ∈ W) →
    ∀ P Q : BlockLaw B, Mixed p n B P → Mixed p n B Q →
    ∀ F, LocalTest n B K F →
      (∫ φ, F φ ∂P.toMeasure) ≤ C * (∫ φ, F φ ∂Q.toMeasure) + ε := by
  obtain ⟨R,hr⟩ := bounded_size hb
  obtain ⟨C,hC,hc⟩ := fixed_marginal p spin h hk.isCompact_closure ho hs R
  refine ⟨C,hC,fun ε he => ?_⟩
  filter_upwards [hc ε he] with n hn
  intro B hB P Q hp hq F hf
  exact hn B (hr n B (fun z => (hB z).mp)) (fun z => (hB z).mpr) P Q hp hq F
    ⟨hf.1,hf.2.1,fun x y he => hf.2.2 x y fun i hi => he i (subset_closure hi)⟩

end Buffered

end QuarticField
end
