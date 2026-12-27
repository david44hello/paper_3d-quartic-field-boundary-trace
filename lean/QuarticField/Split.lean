-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Split
open LatticeGibbs.Quartic

variable {I : Type}
abbrev In (A : I → Prop) := Subtype A
abbrev Out (A : I → Prop) := {i // ¬ A i}

def split (A : I → Prop) [DecidablePred A] :
    (I → ℝ) ≃ᵐ (In A → ℝ) × (Out A → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) A

variable (A : I → Prop) [DecidablePred A]

def left (φ : I → ℝ) (i : In A) := φ i.val
def right (φ : I → ℝ) (i : Out A) := φ i.val
def join (x : In A → ℝ) (y : Out A → ℝ) := (split A).symm (x,y)

theorem projections (x : In A → ℝ) (y : Out A → ℝ) :
    left A (join A x y) = x ∧ right A (join A x y) = y :=
  Prod.mk.inj ((split A).apply_symm_apply (x,y))

theorem join_left (x : In A → ℝ) (y : Out A → ℝ) (i : In A) :
    join A x y i.val = x i := congrFun (projections A x y).1 i

theorem join_right (x : In A → ℝ) (y : Out A → ℝ) (i : Out A) :
    join A x y i.val = y i := congrFun (projections A x y).2 i

theorem reassemble (φ : I → ℝ) : join A (left A φ) (right A φ) = φ :=
  (split A).symm_apply_apply φ

variable [Fintype I]
variable (J : I → I → ℝ) (h r l : I → ℝ)

def Jl (i j : In A) := J i.val j.val
def Jr (i j : Out A) := J i.val j.val

def source (y : Out A → ℝ) (i : In A) :=
  h i.val + ∑ j : Out A, J i.val j.val * y j

def inside (y : Out A → ℝ) := weight (Jl A J) (source A J h y) (left A r) (left A l)
def outside := weight (Jr A J) (right A h) (right A r) (right A l)

theorem split_pair (sym : ∀ i j, J i j = J j i) (φ : I → ℝ) :
    (∑ i, ∑ j, J i j * φ i * φ j) =
    (∑ i : In A, ∑ j : In A, J i.val j.val * φ i.val * φ j.val) +
    (∑ i : Out A, ∑ j : Out A, J i.val j.val * φ i.val * φ j.val) +
      2 * ∑ i : In A, (∑ j : Out A, J i.val j.val * φ j.val) * φ i.val := by
  have eq (i) : (∑ j, J i j * φ i * φ j) =
      (∑ j : In A, J i j.val * φ i * φ j.val) +
      (∑ j : Out A, J i j.val * φ i * φ j.val) :=
    (Fintype.sum_subtype_add_sum_subtype A _).symm
  rw [← Fintype.sum_subtype_add_sum_subtype A (fun i => ∑ j, J i j * φ i * φ j)]
  simp only [eq, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : (∑ i : Out A, ∑ j : In A, J i.val j.val * φ i.val * φ j.val) =
      (∑ i : In A, ∑ j : Out A, J i.val j.val * φ j.val * φ i.val) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j.val i.val]
  have h2 : (∑ i : In A, ∑ j : Out A, J i.val j.val * φ i.val * φ j.val) =
      (∑ i : In A, ∑ j : Out A, J i.val j.val * φ j.val * φ i.val) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1,h2]
  ring

theorem factor (sym : ∀ i j, J i j = J j i) (φ : I → ℝ) :
    weight J h r l φ =
      inside A J h r l (right A φ) (left A φ) * outside A J h r l (right A φ) := by
  unfold inside outside weight
  rw [← Real.exp_add]
  congr 1
  have eq (i : In A) :
      source A J h (right A φ) i * φ i.val - r i.val / 2 * φ i.val ^ 2 - l i.val * φ i.val ^ 4 =
        (h i.val * φ i.val - r i.val / 2 * φ i.val ^ 2 - l i.val * φ i.val ^ 4) +
          (∑ j : Out A, J i.val j.val * φ j.val) * φ i.val := by
    unfold source right; ring
  unfold logWeight
  rw [split_pair A J sym, ← Fintype.sum_subtype_add_sum_subtype A
    (fun i => h i * φ i - r i / 2 * φ i ^ 2 - l i * φ i ^ 4)]
  simp only [left, Jl, Jr, eq, Finset.sum_add_distrib]
  unfold right
  ring

theorem factor_join (sym : ∀ i j, J i j = J j i) (x : In A → ℝ) (y : Out A → ℝ) :
    weight J h r l (join A x y) = inside A J h r l y x * outside A J h r l y := by
  rw [factor A J h r l sym, (projections A x y).1, (projections A x y).2]

theorem preserving :
    MeasurePreserving (split A).symm (volume.prod volume) volume :=
  MeasurePreserving.symm (split A)
    (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) A)

theorem fubini (f : (I → ℝ) → ℝ) (hf : Integrable f) :
    (∫ φ, f φ) = ∫ y, ∫ x, f (join A x y) := by
  rw [← (preserving A).integral_comp' f]
  exact integral_prod_symm _ ((preserving A).integrable_comp_of_integrable hf)

end Split

end QuarticField
end
