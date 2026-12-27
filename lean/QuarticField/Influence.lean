-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SmearMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace BoundaryCost
open PinOrder Mesh
open scoped ContDiff
variable {p : Parameters} {n R : ℕ} {B : Finset Site}

theorem cut_support (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    ∀ᵐ φ ∂(cutPinned p n B η).toMeasure, φ ∈ cutEvent n B :=
  Measure.ae_smul_measure (ae_restrict_mem (cut_measurable n B)) _

theorem cut_integrable (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B)
    (j : ↥B) : Integrable (fun φ => φ j) (cutPinned p n B η).toMeasure := by
  refine Integrable.of_bound (measurable_pi_apply j).aestronglyMeasurable (mesh n)⁻¹ ?_
  filter_upwards [cut_support p n B η] with φ hφ
  rw [Real.norm_eq_abs]
  exact hφ j

def mean (p : Parameters) (n R : ℕ) (b : Bool) (i : ↥(cube n R)) :=
  ∫ φ, φ i ∂(cutPinned p n (cube n R) (fixedPins n R b)).toMeasure

def gap (p : Parameters) (n R : ℕ) (i : ↥(cube n R)) :=
  mean p n R true i - mean p n R false i

theorem gap_nonneg (p : Parameters) (n R : ℕ) (i : ↥(cube n R)) : 0 ≤ gap p n R i := by
  have ho : fixedPins n R false ≤ fixedPins n R true := by
    intro j
    simp [fixedPins, (mesh_pos n).le]
  exact sub_nonneg.mpr ((cut_increasing p n _ ho).monotone (measurable_pi_apply i)
    (fun _ _ h => h i) (cut_integrable _ _ _ _ _) (cut_integrable _ _ _ _ _))

/-- Interior spin influence in boxes with the two extreme pins. -/
def Influence (p : Parameters) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop, ∀ᶠ n in atTop,
    ∀ i : ↥(cube n (4*R)), i.val ∈ cube n R → gap p n (4*R) i ≤ C / √(R:ℝ)

def weights {k : ℕ} (n : ℕ) (B : Finset Site) (f : Fin k → Test)
    (i : Fin k) (j : ↥B) : ℝ := mesh n^3 * f i (point n j.val)

theorem smear_box {k : ℕ} (f : Fin k → Test) (φ : ↥B → ℝ) :
    smear (weights n B f) φ = fun i => boxField n B φ (f i) := by
  ext i
  simp only [smear, weights, boxField, Finset.mul_sum, mul_assoc]

theorem box_expectation {k : ℕ} (f : Fin k → Test) {g : (Fin k → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (b : Bool) :
    expectation (boxes p n R b) (fun X => g (fun i => X (f i))) =
      ∫ φ, g (smear (weights n (cube n R) f) φ)
        ∂(cutPinned p n (cube n R) (fixedPins n R b)).toMeasure := by
  have hm : Measurable (fun X : Field => g (fun i => X (f i))) :=
    hg.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (f i))
  unfold expectation boxes cutField
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable hm.aestronglyMeasurable]
  simp only [smear_box]

theorem Influence.cylinders (h : Influence p) (F : Field → ℝ) (hf : IncreasingCylinder F) :
    ∃ D : ℝ, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      expectation (boxes p n (4*R) true) F - expectation (boxes p n (4*R) false) F ≤
        D / √(R:ℝ) := by
  obtain ⟨C,hC,ht⟩ := h
  obtain ⟨k,f,g,hf,_,hg,⟨A,hA⟩,rfl⟩ := hf
  have hA0 := (norm_nonneg _).trans (hA 0).2
  choose r hr hs using fun i => fixed_support (f i)
  choose M hM using fun i => smear_mass (f i) (hf i)
  refine ⟨A * (∑ i, M i) * C, ?_⟩
  filter_upwards [ht, eventually_all.mpr (fun i => eventually_ge_atTop (r i))] with R hR hlarge
  filter_upwards [hR] with n hn
  let B := cube n (4*R)
  have ho : fixedPins n (4*R) false ≤ fixedPins n (4*R) true := by
    intro j
    simp [fixedPins, (mesh_pos n).le]
  have hw (i j) : 0 ≤ weights n B f i j := mul_nonneg (pow_pos (mesh_pos n) _).le (hf _ _)
  have he (i j) (hij : weights n B f i j ≠ 0) : gap p n (4*R) j ≤ C / √(R:ℝ) := by
    have hz := hs i n j.val (right_ne_zero_of_mul hij)
    refine hn j ((mem_cube ((hr i).trans_le (hlarge i)) j.val).mpr ?_)
    exact ((mem_cube (hr i) _).mp hz).trans_le (Nat.cast_le.mpr (hlarge i))
  rw [box_expectation f hg, box_expectation f hg]
  refine (cylinder_gap (cut_increasing p n B ho) hg (fun x => (hA x).2)
    (fun x => (hA x).1) hw (cut_integrable _ _ _ _) (cut_integrable _ _ _ _) he).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hM i n B)) hA0) (by positivity)

theorem Influence.coalesces (h : Influence p) : Coalesces p := by
  intro F hf ε he
  obtain ⟨D,hD⟩ := h.cylinders F hf
  have ht : Tendsto (fun R : ℕ => D / √(R:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  filter_upwards [hD, ht.eventually (gt_mem_nhds he)] with R hR hl
  filter_upwards [hR] with n hn
  exact hn.trans (le_of_lt hl)

end BoundaryCost

end QuarticField
end
