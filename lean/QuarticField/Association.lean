-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FourFunctions
public import QuarticField.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Association
open LatticeGibbs.Quartic
open scoped ENNReal

theorem rearrange (x x' y y' : ℝ) :
    x*y + x'*y' ≤ (x ⊓ x')*(y ⊓ y') + (x ⊔ x')*(y ⊔ y') := by
  rcases le_total x x' with hx|hx <;> rcases le_total y y' with hy|hy
  · rw [inf_eq_left.mpr hx, inf_eq_left.mpr hy, sup_eq_right.mpr hx, sup_eq_right.mpr hy]
  · rw [inf_eq_left.mpr hx, inf_eq_right.mpr hy, sup_eq_right.mpr hx, sup_eq_left.mpr hy]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [inf_eq_right.mpr hx, inf_eq_left.mpr hy, sup_eq_left.mpr hx, sup_eq_right.mpr hy]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [inf_eq_right.mpr hx, inf_eq_right.mpr hy, sup_eq_left.mpr hx, sup_eq_left.mpr hy, add_comm]

variable {I : Type} [Fintype I] {J : I → I → ℝ} {h g r l : I → ℝ}

theorem log_super (r l : I → ℝ) (hn : ∀ i j, 0 ≤ J i j) (hg : h ≤ g) (x y : I → ℝ) :
    logWeight J h r l x + logWeight J g r l y ≤
      logWeight J h r l (x ⊓ y) + logWeight J g r l (x ⊔ y) := by
  unfold logWeight
  rw [add_add_add_comm, add_add_add_comm (∑ _, _) (1 / 2 * _) (∑ _, _) (1 / 2 * _)]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x i) (y i) with he|he
    · rw [inf_eq_left.mpr he, sup_eq_right.mpr he]
    · rw [inf_eq_right.mpr he, sup_eq_left.mpr he]
      linarith only [mul_nonneg (sub_nonneg.mpr (hg i)) (sub_nonneg.mpr he)]
  · rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.inf_apply, Pi.sup_apply, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (rearrange _ _ _ _) (hn i j)

def D (J : I → I → ℝ) (h r l : I → ℝ) (x : I → ℝ) :=
  ENNReal.ofReal (density J h r l x)

theorem density_order (hn : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (hg : h ≤ g) :
    Four.Ordered (D J h r l) (D J g r l) (D J h r l) (D J g r l) := by
  intro x y
  unfold D
  rw [← ENNReal.ofReal_mul (density_pos _ _ _ _ hl _).le,
    ← ENNReal.ofReal_mul (density_pos _ _ _ _ hl _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold density weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _),
    ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (log_super r l hn hg x y))
    (mul_nonneg (inv_pos.mpr (partitionFn_pos _ _ _ _ hl)).le
      (inv_pos.mpr (partitionFn_pos _ _ _ _ hl)).le)

variable {X : Type} [Lattice X]

structure Stable (S : Set X) : Prop where
  inf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S
  sup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S

theorem stable_Icc (x y : X) : Stable (Set.Icc x y) := by
  exact ⟨fun _ hu _ hv => ⟨le_inf hu.1 hv.1, inf_le_left.trans hu.2⟩,
    fun _ hu _ hv => ⟨hu.1.trans le_sup_left, sup_le hu.2 hv.2⟩⟩

theorem stable_full : Stable (Set.univ : Set X) := ⟨by simp, by simp⟩

theorem restrict_order {a b : X → ℝ≥0∞} (h : Four.Ordered a b a b)
    {S : Set X} (hs : Stable S) :
    Four.Ordered (S.indicator a) (S.indicator b) (S.indicator a) (S.indicator b) := by
  intro x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs.inf x hx y hy), Set.indicator_of_mem (hs.sup x hx y hy)]
        using h x y
    · simp [hy]
  · simp [hx]

theorem order_mul {a b f g : X → ℝ≥0∞}
    (h : Four.Ordered a b a b) (hf : Monotone f) (hg : Monotone g) :
    Four.Ordered (a*f) (b*g) a (b*(f*g)) := by
  intro x y
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm, ← mul_assoc (a _) (b _)]
  exact mul_le_mul' (h x y) (mul_le_mul' (hf le_sup_left) (hg le_sup_right))

end Association

end QuarticField
end
