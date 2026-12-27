-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalizePredictor

@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace
namespace QuarticField.Surface.NormalProjection

variable {l q : ℕ}

/-- Weighted sum of squares of a row. -/
def V (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (i : Fin q) : ℝ :=
  ∑ j, m j * b i j ^ 2

def entry (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (i : Fin q) (j : Fin l) : ℝ :=
  Real.sqrt (m j) * b i j / Real.sqrt (V m b i)

/-- Continuous linear map in Euclidean coordinates. -/
def matrixMap (a : Fin l → Fin q → ℝ) : E q →L[ℝ] E l :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (fun j => ∑ i, a j i * z i)
    map_add' := by
      intro x y
      ext j
      change (∑ i, a j i * (x i + y i)) = (∑ i, a j i * x i) + ∑ i, a j i * y i
      simp only [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro t x
      ext j
      change (∑ i, a j i * (t * x i)) = t * ∑ i, a j i * x i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring }

/-- Map from patch to site coordinates. It is an isometry for positive
weights, positive V and pairwise disjoint row supports. -/
def ι (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) : E q →L[ℝ] E l :=
  matrixMap fun j i => entry m b i j

/-- Reading the normalized patch coordinates. -/
def π (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) : E l →L[ℝ] E q :=
  matrixMap (entry m b)

variable {m : Fin l → ℝ} {b : Fin q → Fin l → ℝ}

theorem ι_apply (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (z : E q) (j : Fin l) :
    ι m b z j = ∑ i, Real.sqrt (m j) * b i j / Real.sqrt (V m b i) * z i := rfl

theorem π_apply (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (x : E l) (i : Fin q) :
    π m b x i = ∑ j, Real.sqrt (m j) * b i j / Real.sqrt (V m b i) * x j := rfl

theorem inner_coords {n : ℕ} (x y : E n) : ⟪x,y⟫ = ∑ j, x j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => Real.inner_apply _ _

theorem pairing (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (z : E q) (x : E l) :
    ⟪ι m b z,x⟫ = ⟪z,π m b x⟫ := by
  rw [inner_coords, inner_coords]
  simp only [ι_apply, π_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem adjoint_ι (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) :
    ContinuousLinearMap.adjoint (ι m b) = π m b := by
  apply ContinuousLinearMap.ext
  intro x
  exact ext_inner_left ℝ fun z =>
    (ContinuousLinearMap.adjoint_inner_right (ι m b) z x).trans (pairing m b z x)

theorem adjoint_π (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) :
    ContinuousLinearMap.adjoint (π m b) = ι m b := by
  rw [← adjoint_ι, ContinuousLinearMap.adjoint_adjoint]

theorem entry_sq (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i) (i : Fin q) :
    (∑ j, (entry m b i j)^2) = 1 := by
  have h (j) : (entry m b i j)^2 = m j * b i j ^ 2 / V m b i := by
    rw [entry, div_pow, mul_pow, Real.sq_sqrt (hm j).le, Real.sq_sqrt (hv i).le]
  simp_rw [h]
  rw [← Finset.sum_div]
  exact div_self (hv i).ne'

theorem entry_orthogonal (m : Fin l → ℝ) (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0)
    {i k : Fin q} (h : i ≠ k) (j : Fin l) : entry m b i j * entry m b k j = 0 := by
  rcases mul_eq_zero.mp (hd i k h j) with he | he <;> simp [entry,he]

theorem π_ι (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) (z : E q) : π m b (ι m b z) = z := by
  ext i
  change (∑ j, entry m b i j * (∑ k, entry m b k j * z k)) = z i
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp_rw [← sq]
    rw [← Finset.sum_mul, entry_sq hm hv, one_mul]
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by rw [entry_orthogonal m hd hk.symm, zero_mul]

theorem isometry_ι (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) : Isometry (ι m b) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro z
  have h := pairing m b z (ι m b z)
  rw [π_ι hm hv hd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Identity minus the composition of the two coordinate maps.
For positive weights, positive V and disjoint rows this projects
orthogonally onto the kernel of the reading map. -/
def Q (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) : E l →L[ℝ] E l :=
  1 - (ι m b).comp (π m b)

theorem Q_apply (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (x : E l) :
    Q m b x = x - ι m b (π m b x) := rfl

theorem Q_symmetric (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (x y : E l) :
    ⟪x,Q m b y⟫ = ⟪Q m b x,y⟫ := by
  rw [Q_apply, Q_apply, inner_sub_right, inner_sub_left, pairing,
    real_inner_comm (ι m b (π m b y)) x, pairing, real_inner_comm (π m b x) (π m b y)]

theorem Q_selfAdjoint (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) :
    IsSelfAdjoint (Q m b) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => (Q_symmetric m b x y).symm

theorem π_Q (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) (x : E l) :
    π m b (Q m b x) = 0 := by
  rw [Q_apply, map_sub, π_ι hm hv hd, sub_self]

theorem Q_project (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) (x : E l) :
    Q m b (Q m b x) = Q m b x := by
  rw [Q_apply m b (Q m b x), π_Q hm hv hd, map_zero, sub_zero]

theorem Q_idempotent (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) : IsIdempotentElem (Q m b) :=
  ContinuousLinearMap.ext (Q_project hm hv hd)

theorem Q_range (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) :
    LinearMap.range (Q m b).toLinearMap = LinearMap.ker (π m b).toLinearMap := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact π_Q hm hv hd y
  · intro hx
    change π m b x = 0 at hx
    refine ⟨x,?_⟩
    change Q m b x = x
    rw [Q_apply,hx,map_zero,sub_zero]

/-- The adjoint is the weighted reading divided by the row norm. -/
theorem adjoint_apply (m : Fin l → ℝ) (b : Fin q → Fin l → ℝ) (x : E l) (i : Fin q) :
    ContinuousLinearMap.adjoint (ι m b) x i =
      (∑ j, Real.sqrt (m j) * b i j * x j) / Real.sqrt (V m b i) := by
  rw [adjoint_ι, π_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem π_zero_iff (hv : ∀ i, 0 < V m b i) (x : E l) :
    π m b x = 0 ↔ ∀ i, (∑ j, Real.sqrt (m j) * b i j * x j) = 0 := by
  have eq (i : Fin q) : π m b x i = 0 ↔
      (∑ j, Real.sqrt (m j) * b i j * x j) = 0 := by
    rw [← adjoint_ι, adjoint_apply, div_eq_zero_iff]
    simp only [(Real.sqrt_pos.mpr (hv i)).ne', or_false]
  constructor
  · intro h i
    apply (eq i).mp
    rw [h]
    rfl
  · intro h
    ext i
    exact (eq i).mpr (h i)

theorem Q_fixed_iff (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) (x : E l) :
    Q m b x = x ↔ π m b x = 0 := by
  constructor
  · intro h
    exact (congrArg (π m b) h).symm.trans (π_Q hm hv hd x)
  · intro h
    rw [Q_apply,h,map_zero,sub_zero]

theorem Q_range_set (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0) :
    Set.range (Q m b) = {x | π m b x = 0} := by
  ext x
  exact SetLike.ext_iff.mp (Q_range hm hv hd) x

/-- All algebraic fields of the coupled drift fibre follow from the
normalized rows. The remaining bound is tested just on the kernel of π. -/
theorem fibre (hm : ∀ j, 0 < m j) (hv : ∀ i, 0 < V m b i)
    (hd : ∀ i k, i ≠ k → ∀ j, b i j * b k j = 0)
    {B : ℝ → E l →L[ℝ] E l} {c : ℝ} (hc : 0 < c)
    (gap : ∀ t > 0, ∀ x, π m b x = 0 → c * ‖x‖ ^ 2 ≤ ⟪x,(1 - B t) x⟫) :
    CoupledDrift.Fibre (Q m b) B c :=
  ⟨hc,Q_project hm hv hd,Q_symmetric m b,fun t ht x hx =>
    gap t ht x ((Q_fixed_iff hm hv hd x).mp hx)⟩

/-- Diagonal multiplication in the normalized site coordinates. -/
def W (w : Fin l → ℝ) : E l →L[ℝ] E l :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j => w j * x j)
    map_add' := by
      intro x y
      ext j
      exact mul_add (w j) (x j) (y j)
    map_smul' := by
      intro t x
      ext j
      change w j * (t * x j) = t * (w j * x j)
      ring }

theorem W_apply (w : Fin l → ℝ) (x : E l) (j : Fin l) : W w x j = w j * x j := rfl

theorem W_symmetric (w : Fin l → ℝ) (x y : E l) :
    ⟪x,W w y⟫ = ⟪W w x,y⟫ := by
  rw [inner_coords,inner_coords]
  exact Finset.sum_congr rfl fun j _ => by rw [W_apply,W_apply]; ring

theorem W_selfAdjoint (w : Fin l → ℝ) : IsSelfAdjoint (W w) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => (W_symmetric w x y).symm

/-- A cutoff constant on each row support commutes with Q.
This identity itself does not require normalization. -/
theorem commute (m : Fin l → ℝ) {w : Fin l → ℝ}
    (hw : ∀ i j k, b i j ≠ 0 → b i k ≠ 0 → w j = w k) : Commute (Q m b) (W w) := by
  apply CoupledDrift.commute_complement
  show (ι m b).comp (π m b) * W w = W w * (ι m b).comp (π m b)
  apply ContinuousLinearMap.ext
  intro x
  change ι m b (π m b (W w x)) = W w (ι m b (π m b x))
  ext j
  simp only [W_apply, ι_apply, π_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : b i j = 0
  · simp [hj]
  by_cases hk : b i k = 0
  · simp [hk]
  rw [hw i j k hj hk]
  ring

/-- Coordinate mask of the retained patches. -/
def P (A : Set (Fin q)) : E q →L[ℝ] E q := W (fun i => if i ∈ A then 1 else 0)

theorem P_apply (A : Set (Fin q)) (z : E q) (i : Fin q) :
    P A z i = if i ∈ A then z i else 0 := by
  rw [P,W_apply]
  split <;> simp

theorem P_project (A : Set (Fin q)) (z : E q) : P A (P A z) = P A z := by
  ext i
  by_cases h : i ∈ A <;> simp [P_apply,h]

theorem P_idempotent (A : Set (Fin q)) : IsIdempotentElem (P A) :=
  ContinuousLinearMap.ext (P_project A)

theorem P_symmetric (A : Set (Fin q)) (z z' : E q) :
    ⟪z,P A z'⟫ = ⟪P A z,z'⟫ := W_symmetric _ z z'

theorem P_selfAdjoint (A : Set (Fin q)) : IsSelfAdjoint (P A) :=
  W_selfAdjoint _

/-- Discarding rows outside the cutoff preserves the composite of
the patch-to-site map and the cutoff. Retained rows may cross the cutoff. -/
theorem retains (m : Fin l → ℝ) {w : Fin l → ℝ} {A : Set (Fin q)}
    (h : ∀ i ∉ A, ∀ j, b i j ≠ 0 → w j = 0) :
    LocalizePredictor.Retains (ι m b) (W w) (P A) := by
  refine ⟨P_project A, P_symmetric A, fun z => ?_⟩
  ext j
  simp only [W_apply, ι_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [P_apply, ite_eq_left hi]
  by_cases hj : b i j = 0
  · simp [hj]
  simp [h i hi j hj]

end QuarticField.Surface.NormalProjection
end
