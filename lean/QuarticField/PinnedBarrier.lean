-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinnedPotential

@[expose] public section
noncomputable section
open Filter
open scoped Classical
namespace QuarticField.Surface
open QuarticField.Geometry Inputs Finset Barrier

variable {n s : ℕ} {m ρ : Torus n s → ℝ} {p : Parameters} {c D C : ℝ}

def pinnedBonds (p : Parameters) (m : Torus n s → ℝ) :=
  conductance (interaction n adj) (p.coupling * mesh n ^ 3) (dirichlet p m)

theorem pinnedBonds_nonneg (spin : PairInequalities) (p : Parameters)
    (m : Torus n s → ℝ) (i j : Torus n s) : 0 ≤ pinnedBonds p m i j :=
  add_nonneg (Cut.bonds_nonneg n i j)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (pow_nonneg (dirichlet_nn spin p m i j) _))

theorem dirichlet_zero (p : Parameters) {x : Torus n s} (hx : m x ≠ 0) (y : Torus n s) :
    dirichlet p m x y = 0 := by simp [dirichlet, pinnedPair, hx]

theorem dirichlet_symm (p : Parameters) (m : Torus n s → ℝ) (x y : Torus n s) :
    dirichlet p m x y = dirichlet p m y x := by
  by_cases hx : m x = 0
  · by_cases hy : m y = 0
    · rw [free_eq p m ⟨x,hx⟩ ⟨y,hy⟩, free_eq p m ⟨y,hy⟩ ⟨x,hx⟩]
      exact pair_symm _ _ _ _ _
    · simp [dirichlet, pinnedPair, hx, hy]
  · by_cases hy : m y = 0 <;> simp [dirichlet, pinnedPair, hx, hy]

private theorem expand_column {I : Type} [Fintype I] (J : I → I → ℝ) (r : I → ℝ)
    (l : ℝ) (P : I → I → ℝ) (i y : I) :
    applyOp (potential J r l P) (conductance J l P) (fun j => P j y) i =
      (r i + 12*l*P i i) * P i y - ∑ j, conductance J l P i j * P j y := by
  simp only [applyOp, potential, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- The diagonal stays unchanged when passing from the free graph to the full
torus. In the expanded column all pinned summands vanish by zero extension. -/
theorem pinned_column (p : Parameters) (m : Torus n s → ℝ) (i y : Off m) :
    let J := fun u v : Off m => interaction n adj u.val v.val
    let l := p.coupling * mesh n ^ 3
    applyOp (pinnedPotential p m) (pinnedBonds p m)
      (fun j => dirichlet p m j y.val) i.val =
    applyOp (potential J (fun _ => diagonal p n) l (freePart p m))
      (conductance J l (freePart p m)) (fun j => freePart p m j y) i := by
  dsimp only [pinnedPotential, pinnedBonds]
  rw [expand_column, expand_column, free_eq p m i i, free_eq p m i y]
  congr 1
  change (∑ j, pinnedBonds p m i.val j * dirichlet p m j y.val) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => m j = 0)
    (fun j => pinnedBonds p m i.val j * dirichlet p m j y.val)]
  have hz : (∑ j : {j // ¬ m j = 0}, pinnedBonds p m i.val j.val * dirichlet p m j.val y.val) = 0 :=
    sum_eq_zero fun j _ => by rw [dirichlet_zero p j.property, mul_zero]
  rw [hz, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [pinnedBonds, conductance, conductance, free_eq p m i j, free_eq p m j y]

/-- The pinned skeleton holds even on the pins, where its left side is
nonpositive. This permits summation over all sources without a cutoff. -/
theorem pinned_skeleton (spin : PairInequalities) (skel : FirstSkeleton)
    (p : Parameters) (m : Torus n s → ℝ) (i y : Torus n s) :
    applyOp (pinnedPotential p m) (pinnedBonds p m) (fun j => dirichlet p m j y) i ≤
      if i = y then 1 else 0 := by
  by_cases hi : m i = 0
  · by_cases hy : m y = 0
    · rw [pinned_column p m ⟨i,hi⟩ ⟨y,hy⟩]
      have h := skeleton (I := Off m) (J := fun u v => interaction n adj u.val v.val)
        skel (fun _ => diagonal p n) (fun _ => 0) 0
        (fun u v => Cut.bonds_symm n u.val v.val) (fun u v => Cut.bonds_nonneg n u.val v.val)
        (fun u => no_loop u.val) (mul_pos p.positive (pow_pos (mesh_pos n) 3)) ⟨i,hi⟩ ⟨y,hy⟩
      simpa only [penalized, zero_mul, add_zero, freePart, Subtype.mk.injEq] using h
    · have hz (j) : dirichlet p m j y = 0 :=
        (dirichlet_symm p m j y).trans (dirichlet_zero p hy j)
      simp [applyOp, hz, show i ≠ y from fun h => hy (h ▸ hi)]
  · simp only [applyOp, dirichlet_zero p hi, mul_zero, zero_add, zero_sub]
    refine le_trans (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
      (pinnedBonds_nonneg spin p m i j) (neg_nonpos.mpr (dirichlet_nn spin p m j y))) ?_
    split <;> norm_num

theorem pinned_source (spin : PairInequalities) (skel : FirstSkeleton)
    (p : Parameters) (layer : Layer m ρ c D) (i : Torus n s) :
    applyOp (pinnedPotential p m) (pinnedBonds p m)
      (fun u => ∑ x, weight ρ x * dirichlet p m u x) i ≤ weight ρ i :=
  collar_source (fun x => (pow_pos (mesh_pos n) 3).le.trans
    (weight_one x (layer.positive x) (layer.upper x))) (pinned_skeleton spin skel p m) i

/-- The purely geometric inverse-distance estimate. The cell volume
is already included in the weight. -/
def WeightedRow (ρ : Torus n s → ℝ) (B : ℝ) : Prop :=
  ∀ u, (∑ x, weight ρ x / (distance u x + mesh n)) ≤ B

theorem weightedRow_of_balls (layer : Layer m ρ c D) {B : ℝ} (hB : 0 ≤ B)
    (balls : ∀ (u : Torus n s) (t : ℝ), mesh n ≤ t → t ≤ R s →
      ballMass (weight ρ) (fun x => distance u x + mesh n) t ≤ B * t^2) :
    WeightedRow ρ (2*B*R s) := by
  intro u
  have ha := (layer.mesh_le u).trans (layer.upper u)
  exact linear_sum (mesh_pos n) (ha.trans (R_one s)) hB
    (fun x => le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (fun x => diameter u x ha) (balls u)

theorem pinned_majorant (spin : PairInequalities) (add : AddBonds) (ctrl : PairControl p n s C)
    (m : Torus n s → ℝ) (i j : Torus n s) :
    dirichlet p m i j * (distance i j + mesh n) ≤ C :=
  (mul_le_mul_of_nonneg_right (dirichlet_bound spin add p m i j)
    (add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le)).trans (ctrl.bound i j)

theorem pinned_bounded (spin : PairInequalities) (add : AddBonds) (ctrl : PairControl p n s C)
    (layer : Layer m ρ c D) {B : ℝ} (rows : WeightedRow ρ B) (i : Torus n s) :
    (∑ j, weight ρ j * dirichlet p m i j) ≤ C * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows i) ctrl.nn)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hw := (pow_pos (mesh_pos n) 3).le.trans (weight_one j (layer.positive j) (layer.upper j))
  have hh := (le_div_iff₀ (show 0 < distance i j + mesh n from
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mesh_pos n))).mpr
      (pinned_majorant spin add ctrl m i j)
  exact (mul_le_mul_of_nonneg_left hh hw).trans_eq (by ring)

def pinJumpCost (p : Parameters) (s : ℕ) (C : ℝ) :=
  96 * p.coupling^2 * C * (26 * C^2 * (side s : ℝ))

/-- The signed contribution of minus J to the operator on a 1-Lipschitz
test is bounded below by a uniform constant times minus the cell volume. -/
theorem pinned_jump (spin : PairInequalities) (add : AddBonds) (ctrl : PairControl p n s C)
    (m b : Torus n s → ℝ) (lip : ∀ i j, |b i - b j| ≤ distance i j) (i : Torus n s) :
    -(pinJumpCost p s C * mesh n ^ 3) ≤
      ∑ j, 96 * (p.coupling * mesh n ^ 3)^2 * dirichlet p m i j ^ 3 * (b i - b j) := by
  let f := dirichlet p m i
  have ha := mesh_pos n
  have hc := ctrl.nn
  have hf : ∀ j, 0 ≤ f j := dirichlet_nn spin p m i
  have hb := pinned_majorant spin add ctrl m i
  have h (j) : -C ≤ f j * (b i - b j) := by
    have ht : f j * distance i j ≤ C :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.le) (hf j)).trans (hb j)
    linarith only [ht, mul_le_mul_of_nonneg_left (abs_le.mp (lip i j)).1 (hf j)]
  calc
    _ ≤ -(96*p.coupling^2*C * (mesh n^3 * (∑ j, f j ^ 2)) * mesh n^3) := by
      unfold pinJumpCost
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (square_sum i f hf hb) (by positivity)) (by positivity))
    _ = ∑ j, 96 * (p.coupling * mesh n^3)^2 * f j ^ 2 * (-C) := by
      simp only [mul_sum, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (h j)
        (by positivity : 0 ≤ 96 * (p.coupling * mesh n^3)^2 * f j ^ 2)) (le_of_eq ?_)
      unfold f
      ring

/-- Geometric data alone. The discrete Laplacian uses the actual values
of b at every neighbour, even when that neighbour is pinned. -/
structure DiscreteBarrier (m ρ b : Torus n s → ℝ) (δ r κ E : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ b i
  upper : ∀ i, b i ≤ ρ i
  lower : ∀ i, m i = 0 → δ * ρ i ≤ b i
  lip : ∀ i j, |b i - b j| ≤ distance i j
  laplace : ∀ i, m i = 0 → ρ i < r →
    κ * weight ρ i - E * mesh n ^ 3 ≤ Infrared.L (interaction n adj) b i

variable {δ r κ E A B : ℝ} {b : Torus n s → ℝ}

theorem pinned_barrier_lower (spin : PairInequalities) (add : AddBonds)
    (ctrl : PairControl p n s C) (layer : Layer m ρ c D) (bar : DiscreteBarrier m ρ b δ r κ E)
    (hA : 0 ≤ A) (hp : ∀ i, -(A / ρ i * mesh n ^ 3) ≤ pinnedPotential p m i)
    (i : Torus n s) (hi : m i = 0) (hr : ρ i < r) :
    κ * weight ρ i - (E + A + pinJumpCost p s C) * mesh n ^ 3 ≤
      applyOp (pinnedPotential p m) (pinnedBonds p m) b i := by
  have hρ := layer.positive i
  have ha := mesh_pos n
  have hv : -(A * mesh n ^ 3) ≤ pinnedPotential p m i * b i := by
    calc
      _ = -(A / ρ i * mesh n ^ 3) * ρ i := by field_simp
      _ ≤ -(A / ρ i * mesh n ^ 3) * b i :=
        mul_le_mul_of_nonpos_left (bar.upper i) (neg_nonpos.mpr (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp i) (bar.nonneg i)
  have hl := bar.laplace i hi hr
  unfold Infrared.L at hl
  simp only [applyOp, pinnedBonds, conductance, add_mul, sum_add_distrib]
  linarith only [hv, hl, pinned_jump spin add ctrl m b bar.lip i]

private theorem collar_width (F : ℝ) (hF : 0 ≤ F) (hr : 0 < r) (hk : 0 < κ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ ∀ z : ℝ, 0 < z → z < t → F ≤ κ/2 * z ^ (-(3/4 : ℝ)) := by
  have ht := (Cut.mesh_small.rpow_const (p := (3/4 : ℝ)) (by right; norm_num)).const_mul F
  rw [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0), mul_zero] at ht
  obtain ⟨j,hj,hj'⟩ := ((Cut.mesh_small.eventually (gt_mem_nhds hr)).and
    (ht.eventually (gt_mem_nhds (half_pos hk)))).exists
  refine ⟨mesh j, mesh_pos j, hj.le, ?_⟩
  intro z hz hzt
  rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hz _)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hzt.le
    (by norm_num : (0:ℝ) ≤ 3/4)) hF).trans hj'.le

/-- At a fixed mesh the comparison constant only needs to dominate the
exterior bound and the reciprocal of the reduced barrier coefficient. -/
theorem pinned_compare (spin : PairInequalities) (skel : FirstSkeleton) (add : AddBonds)
    (ctrl : PairControl p n s C) (layer : Layer m ρ c D)
    (rows : WeightedRow ρ B) (bar : DiscreteBarrier m ρ b δ r κ E)
    (hA : 0 ≤ A) (hp : ∀ i, -(A / ρ i * mesh n ^ 3) ≤ pinnedPotential p m i)
    (hd : 0 < δ) (hk : 0 < κ) {t M : ℝ} (ht : t ≤ r) (hM : 0 ≤ M)
    (hmc : 1 < M * (κ/2)) (hout : C * B ≤ M * (δ*t))
    (hs : ∀ z : ℝ, 0 < z → z < t →
      E + A + pinJumpCost p s C ≤ κ/2 * z ^ (-(3/4 : ℝ))) :
    ∀ u, (∑ x, weight ρ x * dirichlet p m x u) ≤ M * ρ u := by
  let S : Set (Torus n s) := {i | m i = 0 ∧ ρ i < t}
  let f := fun i => ∑ j, weight ρ j * dirichlet p m i j
  have hext (i) (hi : i ∉ S) : f i ≤ M * b i := by
    by_cases hm : m i = 0
    · have hti : t ≤ ρ i := le_of_not_gt fun h => hi ⟨hm,h⟩
      refine (pinned_bounded spin add ctrl layer rows i).trans (hout.trans ?_)
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hti hd.le).trans (bar.lower i hm)) hM
    · simpa [f, dirichlet_zero p hm] using mul_nonneg hM (bar.nonneg i)
  have hbar (i) (hi : i ∈ S) :
      κ/2 * weight ρ i ≤ applyOp (pinnedPotential p m) (pinnedBonds p m) b i := by
    refine le_trans ?_ (pinned_barrier_lower spin add ctrl layer bar hA hp i hi.1
      (hi.2.trans_le ht))
    have h := mul_le_mul_of_nonneg_right (hs _ (layer.positive i) hi.2)
      (pow_pos (mesh_pos n) 3).le
    unfold weight
    linarith only [h]
  have h := Barrier.compare (pinnedPotential p m) (pinnedBonds p m) f b (weight ρ)
    S (κ/2) M (half_pos hk) hmc (pinnedBonds_nonneg spin p m)
    (fun i hi => (mul_pos hd (layer.positive i)).trans_le (bar.lower i hi.1)) bar.nonneg
    (fun i _ => (pow_pos (mesh_pos n) 3).trans_le (weight_one i (layer.positive i) (layer.upper i)))
    hext (fun i _ => pinned_source spin skel p layer i) hbar
  intro u
  refine le_trans (le_of_eq ?_) ((h u).trans (mul_le_mul_of_nonneg_left (bar.upper u) hM))
  exact sum_congr rfl fun x _ => congrArg (weight ρ x * ·) (dirichlet_symm p m x u)

section Uniform
variable {m ρ : ∀ n, Torus n s → ℝ}

/-- S18. All constants and the reduced collar width are chosen before
the mesh index. The conclusion is the collar input of rows_from_collar. -/
theorem pinned_collar (spin : PairInequalities) (skel : FirstSkeleton) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (rows : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, WeightedRow (ρ n) B)
    (bars : ∃ δ r κ E : ℝ, 0 < δ ∧ 0 < r ∧ 0 < κ ∧ 0 ≤ E ∧
      ∀ᶠ n in atTop, ∃ b, DiscreteBarrier (m n) (ρ n) b δ r κ E) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ n in atTop, ∀ u,
      (∑ x, weight (ρ n) x * dirichlet p (m n) x u) ≤ U * ρ n u := by
  obtain ⟨C,hC,hg⟩ := Infrared.pair_lemma spin add dom small dir bump s
  obtain ⟨A,hA,hp⟩ := both_potentials spin add dom small dir bump geom
  obtain ⟨B,hB,hrow⟩ := rows
  obtain ⟨δ,r,κ,E,hd,hr,hk,hE,hbar⟩ := bars
  obtain ⟨t,ht,htr,hs⟩ := collar_width (E+A+pinJumpCost p s C)
    (by unfold pinJumpCost; positivity) hr hk
  let M := max (2 / (κ/2)) (C*B / (δ*t))
  have hM : 0 ≤ M := by unfold M; positivity
  have hmc : 1 < M * (κ/2) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2)
    ((div_le_iff₀ (half_pos hk)).mp (le_max_left _ _))
  have hout : C * B ≤ M * (δ*t) := (div_le_iff₀ (mul_pos hd ht)).mp (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  filter_upwards [hg, geom, hp, hrow, hbar] with n hg' hl hp' hw hb
  obtain ⟨b,hb⟩ := hb
  exact pinned_compare spin skel add hg' hl hw hb hA (fun i => (hp' i).1)
    hd hk htr hM hmc hout hs

/-- The two surface row estimates using only geometric hypotheses in
addition to the stated spin and earlier pair inputs. -/
theorem rows_from_barrier (spin : PairInequalities) (exit : SimonLieb)
    (skel : FirstSkeleton) (add : AddBonds) (dom : GaussianDomination p)
    (small : SmallCubes p) (dir : DirichletColumns) (bump : ChartMoments p)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (rows : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, WeightedRow (ρ n) B)
    (bars : ∃ δ r κ E : ℝ, 0 < δ ∧ 0 < r ∧ 0 < κ ∧ 0 ≤ E ∧
      ∀ᶠ n in atTop, ∃ b, DiscreteBarrier (m n) (ρ n) b δ r κ E) :
    ∃ k₀ M N : ℝ, 0 < k₀ ∧ 0 < M ∧ 0 < N ∧ ∀ k ≥ k₀, ∀ᶠ n in atTop,
      ∀ z : Torus n s, m n z ≠ 0 →
        row (m n) (torusPair p (m n) k) z ≤ 1/k + M * Real.sqrt k / k^2 ∧
        k * (∑ i, m n i * torusPair p (m n) k z i * distance i z ^ 2) ≤
          N * k ^ (-(2/3 : ℝ)) := by
  obtain ⟨C,hC,hg⟩ := Infrared.pair_lemma spin add dom small dir bump s
  obtain ⟨U,hU,hu⟩ := pinned_collar spin skel add dom small dir bump geom rows bars
  obtain ⟨_,hl⟩ := geom.exists
  exact rows_from_collar spin exit skel add small hl.pos hC.le hU hg geom hu

end Uniform

/-- The capped profile in the proof of the surface collar lemma. -/
def collarProfile (a x : ℝ) : ℝ := min x a - (min x a) ^ (5/4 : ℝ)

private theorem profile_bounds {a x : ℝ} (ha : 0 < a) (ha' : a ^ (1/4 : ℝ) ≤ 1/2)
    (hx : 0 ≤ x) : min x a / 2 ≤ collarProfile a x ∧ collarProfile a x ≤ min x a := by
  have hm := le_min hx ha.le
  refine ⟨?_, sub_le_self _ (Real.rpow_nonneg hm _)⟩
  rcases hm.eq_or_lt with he|hp
  · simp [collarProfile, ← he, Real.zero_rpow (by norm_num : (5/4:ℝ) ≠ 0)]
  have hh := (Real.rpow_le_rpow hm (min_le_right x a) (by norm_num : (0:ℝ) ≤ 1/4)).trans ha'
  rw [collarProfile, show (5/4:ℝ) = 1 + 1/4 by norm_num, Real.rpow_add hp, Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left hh hm]

private theorem profile_lip {a x y : ℝ} (ha : 0 < a) (ha' : a ^ (1/4 : ℝ) ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |collarProfile a x - collarProfile a y| ≤ |x-y| := by
  let f (u : ℝ) := u - u ^ (5/4 : ℝ)
  let g (u : ℝ) := 1 - 5/4 * u ^ (1/4 : ℝ)
  have hd (u : ℝ) (_ : u ∈ Set.Icc 0 a) : HasDerivAt f (g u) u := by
    have h := (hasDerivAt_id' u).rpow_const (p := (5/4 : ℝ)) (by right; norm_num)
    simpa [f, g, show (5/4:ℝ) - 1 = 1/4 by norm_num] using (hasDerivAt_id' u).fun_sub h
  have hg (u : ℝ) (hu : u ∈ Set.Icc 0 a) : ‖g u‖ ≤ 1 := by
    have hh := (Real.rpow_le_rpow hu.1 hu.2 (by norm_num : (0:ℝ) ≤ 1/4)).trans ha'
    rw [Real.norm_eq_abs, abs_le]
    unfold g
    constructor <;> linarith [Real.rpow_nonneg hu.1 (1/4 : ℝ)]
  have h := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun u hu => (hd u hu).hasDerivWithinAt) hg
    (show min y a ∈ Set.Icc 0 a from ⟨le_min hy ha.le, min_le_right _ _⟩)
    (show min x a ∈ Set.Icc 0 a from ⟨le_min hx ha.le, min_le_right _ _⟩)
  simp only [Real.norm_eq_abs, one_mul] at h
  refine h.trans ?_
  rcases le_total x a with h₁|h₁ <;> rcases le_total y a with h₂|h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
  · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonpos (sub_nonpos.mpr h₁),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    linarith
  · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonneg (sub_nonneg.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr (h₂.trans h₁))]
    linarith
  · rw [min_eq_right h₁, min_eq_right h₂, sub_self, abs_zero]
    exact abs_nonneg _

/-- To supply the discrete barrier it suffices to bound the nearest-neighbour
second differences in the free tube. All other profile estimates follow from
the distance function and the thickness of the pinned layer. -/
theorem discreteBarrier_of_distance (d : Torus n s → ℝ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (ha' : a ^ (1/4 : ℝ) ≤ 1/2)
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ i j, |d i - d j| ≤ distance i j)
    (hp : ∀ i, m i = 0 → 2 * mesh n < d i) (hρ : ∀ i, ρ i = min 1 (d i + mesh n))
    (hk : 0 < κ)
    (lap : ∀ i, 2 * mesh n < d i → d i < a/2 →
      (κ * (d i) ^ (-(3/4 : ℝ)) - E) * mesh n ^ 3 ≤
        Infrared.L (interaction n adj) (fun j => collarProfile a (d j)) i) :
    DiscreteBarrier m ρ (fun i => collarProfile a (d i)) (a/4) (a/2) κ E := by
  have hn := mesh_pos n
  have hb (i) := profile_bounds ha ha' (hd i)
  constructor
  · intro i
    exact (div_nonneg (le_min (hd i) ha.le) (by norm_num : (0:ℝ) ≤ 2)).trans (hb i).1
  · intro i
    rw [hρ]
    exact (hb i).2.trans (le_min ((min_le_right _ _).trans ha1)
      ((min_le_left _ _).trans (le_add_of_nonneg_right hn.le)))
  · intro i hi
    refine le_trans ?_ (hb i).1
    rw [hρ]
    rcases le_total (d i) a with h|h
    · rw [min_eq_left h]
      have hu : min 1 (d i + mesh n) ≤ d i + mesh n := min_le_right _ _
      have hz : 0 ≤ min 1 (d i + mesh n) := le_min zero_le_one (add_nonneg (hd i) hn.le)
      linarith only [hu, hp i hi, hn, mul_le_mul_of_nonneg_right ha1 hz]
    · rw [min_eq_right h]
      linarith only [ha, mul_le_mul_of_nonneg_left (min_le_left 1 (d i + mesh n)) ha.le]
  · exact fun i j => (profile_lip ha ha' (hd i) (hd j)).trans (hl i j)
  · intro i hi ht
    have he : d i < a/2 := by
      rw [hρ, min_lt_iff] at ht
      rcases ht with h|h <;> linarith
    have hle : d i ≤ ρ i := by
      rw [hρ]
      exact le_min (by linarith) (le_add_of_nonneg_right hn.le)
    have hz : 0 < d i := by linarith [hp i hi]
    have hw := Real.rpow_le_rpow_of_nonpos hz hle (by norm_num : -(3/4 : ℝ) ≤ 0)
    refine le_trans ?_ (lap i (hp i hi) he)
    unfold weight
    linarith only [mul_le_mul_of_nonneg_left hw (mul_pos hk (pow_pos hn 3)).le]

/-- Concrete distance formulation of S18. The weighted ball estimate and
the six-bond second-difference estimate have no dependence on the pair law. -/
theorem pinned_collar_of_distance (spin : PairInequalities) (skel : FirstSkeleton)
    (add : AddBonds) (dom : GaussianDomination p) (small : SmallCubes p)
    (dir : DirichletColumns) (bump : ChartMoments p)
    {m ρ d : ∀ n, Torus n s → ℝ} {a : ℝ}
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ (∀ j, |d n i - d n j| ≤ distance i j) ∧
      (m n i = 0 → 2 * mesh n < d n i) ∧ ρ n i = min 1 (d n i + mesh n))
    (hB : 0 ≤ B)
    (balls : ∀ᶠ n in atTop, ∀ (u : Torus n s) (t : ℝ), mesh n ≤ t → t ≤ R s →
      ballMass (weight (ρ n)) (fun x => distance u x + mesh n) t ≤ B * t^2)
    (ha : 0 < a) (ha1 : a ≤ 1) (ha' : a ^ (1/4 : ℝ) ≤ 1/2) (hk : 0 < κ) (hE : 0 ≤ E)
    (lap : ∀ᶠ n in atTop, ∀ i, 2 * mesh n < d n i → d n i < a/2 →
      (κ * (d n i) ^ (-(3/4 : ℝ)) - E) * mesh n ^ 3 ≤
        Infrared.L (interaction n adj) (fun j => collarProfile a (d n j)) i) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ n in atTop, ∀ u,
      (∑ x, weight (ρ n) x * dirichlet p (m n) x u) ≤ U * ρ n u := by
  refine pinned_collar spin skel add dom small dir bump geom ?_ ?_
  · refine ⟨2*B*R s, by unfold R; positivity, ?_⟩
    filter_upwards [geom, balls] with n hl hb using weightedRow_of_balls hl hB hb
  · refine ⟨a/4,a/2,κ,E,by positivity,by positivity,hk,hE,?_⟩
    filter_upwards [hd, lap] with n hn hl
    exact ⟨_, discreteBarrier_of_distance (d n) ha ha1 ha' (fun i => (hn i).1)
      (fun i => (hn i).2.1) (fun i => (hn i).2.2.1) (fun i => (hn i).2.2.2) hk hl⟩

end QuarticField.Surface
end
