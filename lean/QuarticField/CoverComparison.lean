-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OnePiece

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered LatticeGibbs.Quartic Real

variable {I T X Y : Type} [Fintype I] {n : ℕ}

def partitionMass (p : Parameters) (n : ℕ) (J : I → I → ℝ)
    (h : (T → X) → Y → I → ℝ) (x : T → X) (y : Y) :=
  cutZ J (h x y) (quad p n I) (quartic p n I) (mesh n)

theorem partition_positive (p : Parameters) (n : ℕ) (J : I → I → ℝ)
    (h : (T → X) → Y → I → ℝ) (x : T → X) (y : Y) :
    0 < partitionMass p n J h x y := by
  rw [partitionMass, fraction J _ _ _ _ (qpos p n)]
  exact mul_pos (Cut.admitted_pos (mesh_pos n) p.positive (p.bare n) J (h x y) Finset.univ)
    (partitionFn_pos _ _ _ _ (qpos p n))

/-- The input for one covering piece is a bound on the uncut partition
integrals in a fixed inner block. Pins on other pieces are kept fixed.
The size of the integrated complement does not enter. -/
def SmallBlock (p : Parameters) (n R : ℕ) (J : I → I → ℝ) (B : ℝ) (u v w z : I → ℝ) : Prop :=
  ∃ A : I → Prop, right A u = right A w ∧ right A v = right A z ∧
    Fintype.card (In A) ≤ (cube n R).card ∧
    ∀ x ∈ rangeSet (Out A) (mesh n), ∀ y ∈ rangeSet (Out A) (mesh n),
      let Z := fun f => insideZ A J f (quad p n I) (quartic p n I)
      Z u x * Z v y ≤ exp B * (Z w x * Z z y)

theorem from_blocks (p : Parameters) (spin : Inputs.SpinInequalities)
    (R d : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, ∀ (I T X Y : Type) [Fintype I] (J : I → I → ℝ)
      (h : (T → X) → Y → I → ℝ) (m q : ℕ) (part : T → Fin m),
      m ≤ d*q → (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) →
      (∀ i, ∑ j, J i j ≤ 6*mesh n) → (∀ x y, Cut.FieldCap J (h x y) (mesh n)) →
      (∀ i : Fin m, ∀ x x' : T → X, (∀ j, part j ≠ i → x j = x' j) →
      ∀ y y', SmallBlock p n R J B (h x y) (h x' y') (h x' y) (h x y')) →
      Cross (partitionMass p n J h) (exp ((d * (log 4+B))*q)) := by
  obtain ⟨c,hc,hcost⟩ := uniform_cost p spin
  have hlim := (cut_error_vanishes R hc).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hcost,hlim] with n hn he
  intro I T X Y _ J h m q part hm sym nn hd hcap hblock
  refine covered part (partition_positive p n J h)
    (add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hb) hm ?_
  intro i x x' hx y y'
  obtain ⟨A,hu,hv,hs,hA⟩ := hblock i x x' hx y y'
  have hsmall : 2 * (Fintype.card (In A) : ℝ) * exp (-c / Real.sqrt (mesh n)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hs)
      (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le).trans he.le
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 4), mul_comm (partitionMass p n J h x y')]
  exact one_piece A p (exp_pos B).le hn sym nn hd hsmall
    (hcap _ _) (hcap _ _) (hcap _ _) (hcap _ _) hu hv hA

/-- The site energies of each marked set contribute separate positive
factors, including when evaluated on endpoints of the cut interval. -/
theorem density_log {p : Parameters} {J : I → I → ℝ} {h : (T → X) → Y → I → ℝ}
    {B : ℝ} (hc : Cross (partitionMass p n J h) (exp B))
    {a : (T → X) → ℝ} {b : Y → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (x x' : T → X) (y y' : Y) :
    let D := fun u v => a u * partitionMass p n J h u v * b v
    |log (D x y * D x' y' / (D x y' * D x' y))| ≤ B :=
  (hc.scale (fun i => (ha i).le) (fun j => (hb j).le)).log_bound
    (fun i j => mul_pos (mul_pos (ha i) (partition_positive p n J h i j)) (hb j)) x x' y y'

end Comparison

end QuarticField
end
