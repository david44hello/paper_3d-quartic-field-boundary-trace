-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Evaluation
public import QuarticField.Shells

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Evaluation
open QuarticField.Geometry

/-- Locally a finite sum of point evaluations with arbitrary real
weights. The sites and coefficients may depend on the support set. -/
def Atomic (X : Field) : Prop :=
  ∀ K : Set Space, IsCompact K → ∃ (I : Type) (_ : Fintype I) (a : I → Space) (b : I → ℝ),
    ∀ f ∈ regionTests K, X f = ∑ i, f (a i) * b i

theorem Atomic.local {X : Field} (h : Atomic X) : LocallyHMinus3 X := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    obtain ⟨I, inst, a, b, eq⟩ := h (tsupport f ∪ tsupport g)
      (IsCompact.union f.hasCompactSupport g.hasCompactSupport)
    have hf : f ∈ regionTests (tsupport f ∪ tsupport g) := subset_union_left
    have hg : g ∈ regionTests (tsupport f ∪ tsupport g) := subset_union_right
    have hfg : f+g ∈ regionTests (tsupport f ∪ tsupport g) := tsupport_add f g
    rw [eq _ hfg, eq _ hf, eq _ hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  · intro c f
    obtain ⟨I, inst, a, b, eq⟩ := h (tsupport f) f.hasCompactSupport
    have hf : f ∈ regionTests (tsupport f) := Set.Subset.rfl
    have hcf : c • f ∈ regionTests (tsupport f) := tsupport_smul_subset_right (fun _ => c) f
    rw [eq _ hcf, eq _ hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · intro K hk
    obtain ⟨I, inst, a, b, eq⟩ := h K hk
    refine ⟨∑ i, cost K * |b i|, Finset.sum_nonneg
      (fun _ _ => mul_nonneg (cost_nn _) (abs_nonneg _)), ?_⟩
    intro f hf g hg
    rw [eq _ hf, eq _ hg, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, mul_right_comm (cost K)]
    exact mul_le_mul_of_nonneg_right (test_bound hk f hf g hg _) (abs_nonneg _)

theorem box_atomic (n : ℕ) (B : Finset Site) (φ : ↥B → ℝ) : Atomic (boxField n B φ) := by
  intro K _
  refine ⟨↥B, inferInstance, (fun x => point n x.val), fun x => mesh n ^ 3 * φ x, ?_⟩
  intro f _
  rw [boxField, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sites_finite (n : ℕ) {K : Set Space} (hk : IsCompact K) :
    ∃ S : Finset Site, ∀ x : Site, point n x ∈ K → x ∈ S := by
  obtain ⟨R, hr⟩ := hk.isBounded.subset_closedBall 0
  refine ⟨Geometry.cube ⌈R / mesh n⌉₊, ?_⟩
  intro x hx
  have hm := mesh_pos n
  have hb := hr hx
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  rw [mem_cube, radius]
  refine Finset.sup_le fun i _ => ?_
  have he := (norm_le_pi_norm (point n x) i).trans hb
  rw [point, Real.norm_eq_abs, abs_mul, abs_of_pos hm] at he
  have hz : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    have h := congrArg (fun v : ℤ => (v : ℝ)) (Int.natCast_natAbs (x i))
    simpa only [Int.cast_abs, Int.cast_natCast] using h
  have hle : ((x i).natAbs : ℝ) ≤ R / mesh n := by
    rw [hz, le_div_iff₀ hm, mul_comm]
    exact he
  exact_mod_cast hle.trans (Nat.le_ceil (R / mesh n))

theorem torus_atomic (n s : ℕ) (φ : Torus n s → ℝ) : Atomic (torusField n s φ) := by
  intro K hk
  obtain ⟨S,hS⟩ := sites_finite n hk
  let coeff (x : Site) := φ (fun i => (x i : ZMod (period n s)))
  refine ⟨↥S, inferInstance, (fun x => point n x.val), fun x => mesh n ^ 3 * coeff x.val, ?_⟩
  intro f hf
  have hs (x : Site) (hx : x ∉ S) : f (point n x) * coeff x = 0 := by
    have h0 := Function.support_subset_iff'.mp ((subset_tsupport f).trans hf)
      (point n x) (fun hin => hx (hS x hin))
    rw [h0, zero_mul]
  change mesh n ^ 3 * (∑' x, f (point n x) * coeff x) = _
  rw [tsum_eq_sum hs, Finset.mul_sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lift_law {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {X : Ω → Field} (hx : Measurable X) (h : ∀ ω, LocallyHMinus3 (X ω)) :
    FieldLaw (μ.map X) := by
  let Y : Ω → SobolevField := fun ω => ⟨X ω, h ω⟩
  have hy : Measurable Y := hx.subtype_mk
  refine ⟨μ.map Y, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtypeVal hy]
  rfl

theorem box_law (n : ℕ) (B : Finset Site) (μ : ProbabilityMeasure (↥B → ℝ)) :
    FieldLaw (μ.map (boxField n B)) :=
  lift_law μ (measurable_boxField n B) fun φ => (box_atomic n B φ).local

theorem torus_law (n s : ℕ) (μ : ProbabilityMeasure (Torus n s → ℝ)) :
    FieldLaw (μ.map (torusField n s)) :=
  lift_law μ (measurable_torusField n s) fun φ => (torus_atomic n s φ).local

end Evaluation

end QuarticField
end
