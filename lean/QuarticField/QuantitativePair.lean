-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairConsequences
public import QuarticField.FKG
public import QuarticField.CutBoxes

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace QuarticField.ReferencePair
open PeriodicMass Threshold LatticeGibbs.Quartic

variable {n s R : ℕ}

/-- The quotient in each coordinate lies between -R and R because
the torus side is at least one in physical units. -/
def wrapTile (s : ℕ) (x : ↥(cube n R)) : Geometry.Box R :=
  ⟨fun i => x.val i / (period n s : ℤ), by
    have hp : 0 < (period n s : ℤ) := by have := Geometry.long n s; omega
    have hd : 2^(n+1) ≤ period n s :=
      Nat.le_mul_of_pos_left _ (by unfold side; omega)
    have hb : (R : ℤ) * 2^(n+1) ≤ R * (period n s : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
    simp only [Geometry.cube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hx := Finset.mem_Icc.mp x.property
    have hlo : 1 - (R : ℤ) * 2^(n+1) ≤ x.val i := hx.1 i
    have hhi : x.val i ≤ (R : ℤ) * 2^(n+1) - 1 := hx.2 i
    refine ⟨(Int.le_ediv_iff_mul_le hp).mpr ?_, ((Int.ediv_lt_iff_lt_mul hp).mpr ?_).le⟩
    · rw [neg_mul]
      omega
    · omega⟩

theorem wrap_tile_injective (n s R : ℕ) :
    Function.Injective (fun x : ↥(cube n R) => (wrapTile s x, Critical.wrap n s x.val)) := by
  intro x y h
  obtain ⟨hq, hr⟩ := Prod.mk.inj h
  apply Subtype.ext
  funext i
  have he : x.val i / (period n s : ℤ) = y.val i / (period n s : ℤ) :=
    congrFun (congrArg Subtype.val hq) i
  have hm := congrArg (fun u : ZMod (period n s) => (u.val : ℤ)) (congrFun hr i)
  simp only [Critical.wrap, ZMod.val_intCast] at hm
  rw [← Int.emod_add_mul_ediv (x.val i) (period n s : ℤ), hm, he, Int.emod_add_mul_ediv]

/-- A nonnegative torus sum pays at most one copy per possible tile,
even when the observation cube is larger than a fundamental domain. -/
theorem sum_wrap_le (R : ℕ) {f : Torus n s → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ x : ↥(cube n R), f (Critical.wrap n s x.val)) ≤
      (2 * (R : ℝ) + 1)^3 * ∑ i, f i := by
  let e := fun x : ↥(cube n R) => (wrapTile s x, Critical.wrap n s x.val)
  have hi : Function.Injective e := wrap_tile_injective n s R
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun z : Geometry.Box R × Torus n s => f z.2)
    (Finset.subset_univ (Finset.univ.image e)) (fun i _ _ => hf i.2)
  rw [Finset.sum_image hi.injOn, Fintype.sum_prod_type] at hs
  dsimp only at hs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
    Geometry.cube_card] at hs
  push_cast at hs
  exact hs

theorem torus_pair_integrable (p : Parameters) (m : ℝ) (i j : Torus n s) :
    Integrable (fun x => x i * x j) (torus p s n m).toMeasure :=
  integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i j

/-- Association bounds the pair moment below by the product of the
two means. Translation invariance makes this product a square. -/
theorem torus_pair_nonneg (p : Parameters) (m : ℝ) (i j : Torus n s) :
    0 ≤ ∫ x, x i * x j ∂(torus p s n m).toMeasure := by
  let μ := (torus p s n m).toMeasure
  have rel : Association.Related μ μ :=
    Association.uncut (J := interaction n (@adj (ZMod (period n s)) _))
      (h := fun _ => mesh n ^ 3 * 0 + 0)
      (r := fun _ => diagonal {p with mass := m, field := 0} n)
      (l := fun _ => p.coupling * mesh n ^ 3) (Cut.bonds_nonneg n)
      (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) le_rfl
  have hi (k : Torus n s) : Integrable (fun x => x k) μ := by
    have h1 : Integrable (fun x => x k ^ 1) μ :=
      integrable_coord_pow _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) k 1
    simpa only [pow_one] using h1
  have he (k : Torus n s) : (∫ x, x k ∂μ) = ∫ x, x 0 ∂μ := by
    simpa only [add_zero] using translation p s n m k (fun x => x 0)
  have h := rel.fkg (f := fun x => x i) (g := fun x => x j)
    (measurable_pi_apply i) (measurable_pi_apply j) (fun _ _ h => h i) (fun _ _ h => h j)
    (hi i) (hi j) (torus_pair_integrable p m i j)
  rw [he i, he j, ← sq] at h
  exact (sq_nonneg _).trans h

/-- A single row of the lifted pair function, with one cell volume
per entry, is bounded by the torus susceptibility times the tile count. -/
theorem wrapped_row_le (p : Parameters) (m : ℝ) (R : ℕ) (i : Torus n s) :
    mesh n ^ 3 * (∑ j : ↥(cube n R),
      ∫ x, x i * x (Critical.wrap n s j.val) ∂(torus p s n m).toMeasure) ≤
      (2 * (R : ℝ) + 1)^3 * chi p m n s := by
  have h := sum_wrap_le R (torus_pair_nonneg p m i)
  rw [row_invariant p s n m i] at h
  refine (mul_le_mul_of_nonneg_left h (pow_pos (mesh_pos n) 3).le).trans_eq ?_
  rw [mul_left_comm]
  rfl

/-- Finite-mesh estimate for a physical observation cube. The outer
sum costs its physical volume and only the inner sum needs the bound
on the multiplicity of wrapping. -/
theorem wrapped_pair_bound (p : Parameters) (m : ℝ) (n s R : ℕ) :
    let μ := (torus p s n m).toMeasure
    let φ := fun (x : Torus n s → ℝ) (i : ↥(cube n R)) =>
      mesh n ^ 3 * x (Critical.wrap n s i.val)
    (∀ i j, Integrable (fun x => φ x i * φ x j) μ) ∧
    (∀ i j, 0 ≤ ∫ x, φ x i * φ x j ∂μ) ∧
    (∑ i, ∑ j, ∫ x, φ x i * φ x j ∂μ) ≤
      (2 * (R : ℝ))^3 * ((2 * (R : ℝ) + 1)^3 * chi p m n s) := by
  intro μ φ
  let w := fun i : ↥(cube n R) => Critical.wrap n s i.val
  have hp := pow_pos (mesh_pos n) 3
  have he (i j : ↥(cube n R)) (x : Torus n s → ℝ) :
      φ x i * φ x j = mesh n ^ 3 * (mesh n ^ 3 * (x (w i) * x (w j))) := by
    unfold φ w
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp_rw [he]
    exact ((torus_pair_integrable p m (w i) (w j)).const_mul _).const_mul _
  · intro i j
    simp_rw [he, integral_const_mul]
    exact mul_nonneg hp.le (mul_nonneg hp.le (torus_pair_nonneg p m (w i) (w j)))
  have hrow (i : ↥(cube n R)) :
      (∑ j, ∫ x, φ x i * φ x j ∂μ) ≤
        mesh n ^ 3 * ((2 * (R : ℝ) + 1)^3 * chi p m n s) := by
    simp_rw [he, integral_const_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (wrapped_row_le p m R (w i)) hp.le
  have hv : ((cube n R).card : ℝ) * mesh n ^ 3 ≤ (2 * (R : ℝ))^3 := by
    refine (mul_le_mul_of_nonneg_right (cube_card_bound n R) hp.le).trans_eq ?_
    rw [← mul_pow, div_mul_cancel₀ _ (mesh_pos n).ne']
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (mul_nonneg (by positivity) (PeriodicMass.nonneg p s n m))

/-- Uniform pair control for the atomic weights of a fixed chart on
a fixed torus. The observation cube may cross any number of periods. -/
theorem quantitative_pair {p : Parameters} (h : Bound p) (m : ℝ) (s R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := (torus p s n m).toMeasure
      let φ := fun (x : Torus n s → ℝ) (i : ↥(cube n R)) =>
        mesh n ^ 3 * x (Critical.wrap n s i.val)
      (∀ i j, Integrable (fun x => φ x i * φ x j) μ) ∧
      (∀ i j, 0 ≤ ∫ x, φ x i * φ x j ∂μ) ∧
      (∑ i, ∑ j, ∫ x, φ x i * φ x j ∂μ) ≤ C := by
  obtain ⟨B, hB⟩ := h.finite m s
  refine ⟨(2 * (R : ℝ))^3 * ((2 * (R : ℝ) + 1)^3 * |B|) + 1, by positivity, ?_⟩
  filter_upwards [hB] with n hn
  obtain ⟨hi, hnn, hsum⟩ := wrapped_pair_bound p m n s R
  refine ⟨hi, hnn, hsum.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hn.trans (le_abs_self B)) (by positivity)) (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)

end QuarticField.ReferencePair
end
