-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CollarLaplacian
public import QuarticField.Euclidean

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical
namespace QuarticField.Surface
open QuarticField.Geometry

variable {n s : ℕ}

private theorem weight_comparison {ρ σ : Torus n s → ℝ} (i : Torus n s)
    (hp : 0 < ρ i) (hq : 0 < σ i) (h : σ i ≤ 2 * ρ i) :
    weight ρ i ≤ 2 * weight σ i := by
  have hpow : σ i ^ (3/4 : ℝ) ≤ 2 * ρ i ^ (3/4 : ℝ) := by
    refine (Real.rpow_le_rpow hq.le h (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (by norm_num) (by norm_num)) (Real.rpow_nonneg hp.le _)
  rw [weight, weight, mul_left_comm, Real.rpow_neg hp.le, Real.rpow_neg hq.le]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (mesh_pos _) _).le
  rw [← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _), one_mul]
  exact hpow

/-- Transfer a barrier between comparable regularized distances. Halving
the barrier keeps it under the smaller distance. Halving the collar width
keeps the Laplacian test inside its original range. -/
theorem DiscreteBarrier.half {m ρ σ b : Torus n s → ℝ} {δ t κ E : ℝ}
    (bar : DiscreteBarrier m σ b δ t κ E) (hδ : 0 < δ) (hκ : 0 < κ)
    (hc : ∀ i, 0 < ρ i ∧ ρ i ≤ σ i ∧ σ i ≤ 2 * ρ i) :
    DiscreteBarrier m ρ (fun i => b i / 2) (δ/2) (t/2) (κ/4) (E/2) := by
  constructor
  · intro i
    exact div_nonneg (bar.nonneg i) zero_le_two
  · intro i
    linarith only [bar.upper i, (hc i).2.2]
  · intro i hi
    linarith only [bar.lower i hi, mul_le_mul_of_nonneg_left (hc i).2.1 hδ.le]
  · intro i j
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [bar.lip i j, abs_nonneg (b i - b j)]
  · intro i hi ht
    obtain ⟨hp,hlo,hup⟩ := hc i
    have hw := weight_comparison i hp (hp.trans_le hlo) hup
    have hl := bar.laplace i hi (by linarith only [hup,ht])
    have he : Infrared.L (interaction n adj) (fun j => b j / 2) i =
        Infrared.L (interaction n adj) b i / 2 := by
      simp only [Infrared.L, ← sub_div, ← mul_div_assoc, Finset.sum_div]
    rw [he]
    linarith only [hl, mul_le_mul_of_nonneg_left hw hκ.le]

/-- The Taylor expansion and the gap at free sites use d. The auxiliary
singular weight uses w. -/
theorem barriers_of_comparable_taylor {m ρ d w : ∀ n, Torus n s → ℝ} {r C : ℝ}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ w n i ∧ w n i ≤ d n i ∧ d n i ≤ 2 * w n i ∧
      (∀ j, |d n i - d n j| ≤ distance i j) ∧
      (m n i = 0 → 2 * mesh n < d n i) ∧ ρ n i = min 1 (w n i + mesh n))
    (hr : 0 < r) (hc : 0 ≤ C) (tay : ∀ᶠ n in atTop, CollarTaylor (d n) r C) :
    ∃ δ t κ E : ℝ, 0 < δ ∧ 0 < t ∧ 0 < κ ∧ 0 ≤ E ∧
      ∀ᶠ n in atTop, ∃ b, DiscreteBarrier (m n) (ρ n) b δ t κ E := by
  let σ := fun n i => min 1 (d n i + mesh n)
  have hσ : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ (∀ j, |d n i - d n j| ≤ distance i j) ∧
      (m n i = 0 → 2 * mesh n < d n i) ∧ σ n i = min 1 (d n i + mesh n) := by
    filter_upwards [hd] with n hn
    intro i
    obtain ⟨hw,hl,_,hlip,hpin,_⟩ := hn i
    exact ⟨hw.trans hl,hlip,hpin,rfl⟩
  obtain ⟨δ,t,κ,E,hδ,ht,hκ,hE,hb⟩ := barriers_of_taylor hσ hr hc tay
  refine ⟨δ/2,t/2,κ/4,E/2,by positivity,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hb,hd] with n hbar hn
  obtain ⟨b,bar⟩ := hbar
  refine ⟨_,bar.half hδ hκ ?_⟩
  intro i
  obtain ⟨hw,hl,hu,_,_,he⟩ := hn i
  have ha := mesh_pos n
  rw [he]
  refine ⟨lt_min zero_lt_one (add_pos_of_nonneg_of_pos hw ha),
    min_le_min le_rfl (add_le_add hl le_rfl), ?_⟩
  unfold σ
  rcases le_total 1 (w n i + mesh n) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith only [hu,ha])

/-- Physical representative in the centred periodic chart. -/
abbrev gridPoint (x : Torus n s) : Space := point n (Critical.coord x)

/-- The distance used to build the smooth barrier, capped beyond the tube. -/
def cappedEuclidean (S : Set Space) (x : Torus n s) : ℝ :=
  min 1 (euclideanTo S (gridPoint x))

/-- The raw maximum-norm distance controls the auxiliary singular weight. -/
def gridMaxDist (S : Set Space) (x : Torus n s) : ℝ :=
  Metric.infDist (gridPoint x) S

def barrierRho (S : Set Space) (x : Torus n s) : ℝ :=
  min 1 (gridMaxDist S x + mesh n)

variable {S : Set Space} {R : ℝ}

theorem grid_distance_compare (hS : IsCompact S) (hne : S.Nonempty) (x : Torus n s) :
    min 1 (gridMaxDist S x) ≤ cappedEuclidean S x ∧
    cappedEuclidean S x ≤ 2 * min 1 (gridMaxDist S x) := by
  obtain ⟨hl,hu⟩ := surface_distance_compare hS hne (gridPoint x)
  unfold cappedEuclidean gridMaxDist
  refine ⟨min_le_min le_rfl hl, ?_⟩
  rcases le_total 1 (Metric.infDist (gridPoint x) S) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hu

theorem barrierRho_capped (S : Set Space) (x : Torus n s) :
    barrierRho S x = min 1 (min 1 (gridMaxDist S x) + mesh n) := by
  unfold barrierRho
  rcases le_total (gridMaxDist S x) 1 with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right (mesh_pos n).le)),
      min_eq_left (le_add_of_nonneg_right (mesh_pos n).le)]

theorem gridPoint_bound (hS : IsCompact S) (hne : S.Nonempty) (hball : S ⊆ Metric.ball 0 R)
    {x : Torus n s} (hx : cappedEuclidean S x < 1) : ‖gridPoint x‖ < R + 1 := by
  have hlt : euclideanTo S (gridPoint x) < 1 :=
    (min_lt_iff.mp hx).resolve_left (lt_irrefl _)
  have hd := (surface_distance_compare hS hne (gridPoint x)).1.trans_lt hlt
  obtain ⟨z,hz,he⟩ := hS.exists_infDist_eq_dist hne (gridPoint x)
  rw [he] at hd
  rw [← dist_zero_right]
  exact (dist_triangle _ z _).trans_lt (by linarith only [hd, Metric.mem_ball.mp (hball hz)])

/-- A shortest lift realizes exactly the periodic Euclidean displacement. -/
theorem euclideanDist_lift (x y : Torus n s) (z : Space) :
    euclideanDist (z + point n (lift y x)) z = distance y x := by
  rw [euclideanDist, EuclideanSpace.dist_eq, distance, sqDist]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change dist (z i + mesh n * ((lift y x i : ℤ) : ℝ)) (z i) ^ 2 = _
  rw [Real.dist_eq, add_sub_cancel_left, sq_abs, mul_pow, lift, axis, mul_pow, cast_abs_sq]

private theorem coord_of_short_rep {x : Torus n s} {u : Site}
    (hu : ∀ i, x i = (u i : ZMod (period n s))) (hb : ‖point n u‖ < (side s : ℝ)/2) :
    Critical.coord x = u := by
  apply Critical.unroll hu
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (u i).natAbs)
  have hz := congrArg (fun v : ℤ => (v:ℝ)) (Int.natCast_natAbs (u i))
  simp only [Int.cast_abs, Int.cast_natCast] at hz
  have hi' := (norm_le_pi_norm (point n u) i).trans_lt hb
  rw [point, Real.norm_eq_abs, abs_mul, abs_of_pos (mesh_pos n), ← hz] at hi'
  have ht : (2:ℝ) * radius u < period n s := by
    apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
    rw [mesh_period, radius, hi]
    linarith only [hi']
  exact_mod_cast ht

/-- With one endpoint in the unit tube a displacement of length below
one does not cross a periodic face. No choice of lift on a face is used. -/
theorem gridPoint_unroll {x y : Torus n s} (hR : 0 ≤ R) (hs : 8*(R+1) < (side s : ℝ))
    (hx : ‖gridPoint x‖ < R+1) (hy : distance y x < 1) :
    gridPoint y = gridPoint x + point n (lift y x) := by
  let u := Critical.coord x + lift y x
  have he : point n u = gridPoint x + point n (lift y x) := by
    ext i
    simp [point, gridPoint, u, mul_add]
  have hdist : dist (point n u) (gridPoint x) < 1 := by
    rw [he]
    exact (euclidean_compare _ _).1.trans_lt ((euclideanDist_lift x y _).trans_lt hy)
  have hb : ‖point n u‖ < (side s : ℝ)/2 := by
    refine (norm_le_norm_sub_add (point n u) (gridPoint x)).trans_lt ?_
    rw [← dist_eq_norm]
    linarith only [hdist,hx,hs,hR]
  have hu : Critical.coord y = u := coord_of_short_rep (fun i => by
    simp [u, Critical.coord, lift]) hb
  exact (congrArg (point n) hu).trans he

private theorem cappedEuclidean_sub (hS : IsCompact S) (hne : S.Nonempty)
    (hball : S ⊆ Metric.ball 0 R) (hs : 8*(R+1) < (side s : ℝ)) (x y : Torus n s) :
    cappedEuclidean S y - cappedEuclidean S x ≤ distance y x := by
  have h0 : 0 ≤ cappedEuclidean S x := le_min zero_le_one Metric.infDist_nonneg
  have h1 : cappedEuclidean S y ≤ 1 := min_le_left _ _
  by_cases hdist : distance y x < 1
  · by_cases hx : cappedEuclidean S x < 1
    · obtain ⟨z,hz⟩ := hne
      have hR := dist_nonneg.trans (Metric.mem_ball.mp (hball hz)).le
      have he := gridPoint_unroll hR hs (gridPoint_bound hS ⟨z,hz⟩ hball hx) hdist
      have h := euclideanTo_lip S (gridPoint y) (gridPoint x)
      rw [he, euclideanDist_lift] at h
      unfold cappedEuclidean
      rw [he]
      refine (le_abs_self _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ h))
      rw [sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · exact (sub_nonpos.mpr (h1.trans (not_lt.mp hx))).trans (Real.sqrt_nonneg _)
  exact (sub_le_self _ h0).trans (h1.trans (not_lt.mp hdist))

/-- The capped chart distance is globally Lipschitz in the periodic metric.
Beyond the unit tube the cap handles pairs on opposite faces. -/
theorem cappedEuclidean_lip (hS : IsCompact S) (hne : S.Nonempty)
    (hball : S ⊆ Metric.ball 0 R) (hs : 8*(R+1) < (side s : ℝ)) (x y : Torus n s) :
    |cappedEuclidean S x - cappedEuclidean S y| ≤ distance x y := by
  refine abs_le.mpr ⟨?_, cappedEuclidean_sub hS hne hball hs y x⟩
  have h := cappedEuclidean_sub hS hne hball hs x y
  rw [distance_symm y x] at h
  linarith only [h]

/-- Inside the unit tube the six torus neighbours are precisely the six
axis translations of the physical representative. -/
theorem gridPoint_step (hS : IsCompact S) (hne : S.Nonempty)
    (hball : S ⊆ Metric.ball 0 R) (hs : 8*(R+1) < (side s : ℝ))
    {x : Torus n s} (hx : cappedEuclidean S x < 1) (ha : mesh n < 1) (i : Fin 3) (b : Bool) :
    gridPoint (step x (i,b)) = gridPoint x + Pi.single i (if b then mesh n else -mesh n) := by
  obtain ⟨z,hz⟩ := hne
  have hR := dist_nonneg.trans (Metric.mem_ball.mp (hball hz)).le
  rw [gridPoint_unroll hR hs (gridPoint_bound hS ⟨z,hz⟩ hball hx)
    ((collar_step_length x i b).trans_lt ha)]
  congr 1
  ext j
  by_cases he : j = i
  · subst j
    cases b <;> simp [point, lift, step, one_lift, neg_lift]
  · simp [point, lift, step, he]

theorem cappedEuclidean_uncapped {x : Torus n s} (hx : cappedEuclidean S x < 1) :
    cappedEuclidean S x = euclideanTo S (gridPoint x) :=
  min_eq_right ((min_lt_iff.mp hx).resolve_left (lt_irrefl _)).le

end QuarticField.Surface

namespace QuarticField.Inputs
open Surface

end QuarticField.Inputs

namespace QuarticField.Surface
open QuarticField.Geometry Inputs
variable {n s : ℕ} {S : Set Space} {R r C : ℝ}

/-- The continuum input supplies the grid Taylor data on every mesh.
The shorter tube keeps the centre and both neighbours below the cap. -/
theorem grid_collar_taylor (hS : IsCompact S) (hne : S.Nonempty)
    (hball : S ⊆ Metric.ball 0 R) (hs : 8*(R+1) < (side s : ℝ))
    (tube : TubularDistanceTaylor S r C) :
    CollarTaylor (cappedEuclidean S : Torus n s → ℝ) (min 1 r) C := by
  intro x hx ht
  have ha := mesh_pos n
  have h1 : cappedEuclidean S x < 1/2 := by linarith only [ht, min_le_left (1:ℝ) r]
  have hlt : cappedEuclidean S x < 1 := by linarith only [h1]
  have hmesh : mesh n < 1 := by linarith only [h1,hx]
  have he := cappedEuclidean_uncapped hlt
  have hpos : 0 < euclideanTo S (gridPoint x) := by linarith only [ha, hx, he]
  have hrad : euclideanTo S (gridPoint x) < r := by
    linarith only [ht, min_le_right (1:ℝ) r, hpos, he]
  obtain ⟨g,hg,hg'⟩ := tube _ hpos hrad
  refine ⟨g,hg,?_⟩
  intro i
  have hh (b : Bool) : cappedEuclidean S (step x (i,b)) =
      euclideanTo S (gridPoint x + Pi.single i (if b then mesh n else -mesh n)) := by
    have h := (le_abs_self _).trans (cappedEuclidean_lip hS hne hball hs (step x (i,b)) x)
    rw [collar_step_length] at h
    have hy : cappedEuclidean S (step x (i,b)) < 1 := by linarith only [h, hx, h1]
    rw [cappedEuclidean_uncapped hy, gridPoint_step hS hne hball hs hlt hmesh]
  have hm : mesh n ≤ euclideanTo S (gridPoint x) / 2 := by linarith only [he,hx]
  constructor
  · rw [hh true, he]
    exact hg' i (mesh n) (by rwa [abs_of_pos ha])
  · rw [hh false, he]
    simpa only [Bool.false_eq_true, ite_false, neg_mul, sub_neg_eq_add, neg_sq] using
      hg' i (-mesh n) (by rwa [abs_neg, abs_of_pos ha])

/-- The closed Euclidean pin test gives a strict gap at free sites.
The mesh condition handles the cap. -/
theorem free_cappedEuclidean {m : Torus n s → ℝ}
    (ha : 2 * mesh n < 1)
    (pins : ∀ x, euclideanTo S (gridPoint x) ≤ 2 * mesh n → m x ≠ 0)
    (x : Torus n s) (hx : m x = 0) : 2 * mesh n < cappedEuclidean S x :=
  lt_min ha (lt_of_not_ge fun h => pins x h hx)

/-- Uniform barriers for the Euclidean layer. The regularized distance in
the weight uses the maximum norm, with the cap applied after adding mesh. -/
theorem barriers_of_grid {m ρ : ∀ n, Torus n s → ℝ}
    (hS : IsCompact S) (hne : S.Nonempty) (hball : S ⊆ Metric.ball 0 R)
    (hs : 8*(R+1) < (side s : ℝ)) (hr : 0 < r) (hC : 0 ≤ C)
    (tube : TubularDistanceTaylor S r C)
    (pins : ∀ᶠ n in atTop, ∀ i, euclideanTo S (gridPoint i) ≤ 2 * mesh n → m n i ≠ 0)
    (hρ : ∀ᶠ n in atTop, ∀ i, ρ n i = min 1 (gridMaxDist S i + mesh n)) :
    ∃ δ t κ E : ℝ, 0 < δ ∧ 0 < t ∧ 0 < κ ∧ 0 ≤ E ∧
      ∀ᶠ n in atTop, ∃ b, DiscreteBarrier (m n) (ρ n) b δ t κ E := by
  refine barriers_of_comparable_taylor (d := fun _ => cappedEuclidean S)
    (w := fun _ i => min 1 (gridMaxDist S i)) ?_ (lt_min zero_lt_one hr) hC
    (Eventually.of_forall fun _ => grid_collar_taylor hS hne hball hs tube)
  filter_upwards [pins,hρ,Cut.mesh_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hp hρ' ha
  intro i
  have hh := grid_distance_compare hS hne i
  exact ⟨le_min zero_le_one Metric.infDist_nonneg, hh.1, hh.2, cappedEuclidean_lip hS hne hball hs i,
    free_cappedEuclidean (by linarith only [ha]) hp i, (hρ' i).trans (barrierRho_capped S i)⟩

/-- S18 with the barrier discharged. The weighted inverse-distance
row is the separate geometric summability requirement. -/
theorem pinned_collar_of_grid {m ρ : ∀ n, Torus n s → ℝ} {p : Parameters} {c D : ℝ}
    (spin : PairInequalities) (skel : FirstSkeleton) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D)
    (rows : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, WeightedRow (ρ n) B)
    (hS : IsCompact S) (hne : S.Nonempty) (hball : S ⊆ Metric.ball 0 R)
    (hs : 8*(R+1) < (side s : ℝ)) (hr : 0 < r) (hC : 0 ≤ C)
    (tube : TubularDistanceTaylor S r C)
    (pins : ∀ᶠ n in atTop, ∀ i, euclideanTo S (gridPoint i) ≤ 2 * mesh n → m n i ≠ 0)
    (hρ : ∀ᶠ n in atTop, ∀ i, ρ n i = min 1 (gridMaxDist S i + mesh n)) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ n in atTop, ∀ u,
      (∑ x, weight (ρ n) x * dirichlet p (m n) x u) ≤ U * ρ n u :=
  pinned_collar spin skel add dom small dir bump geom rows
    (barriers_of_grid hS hne hball hs hr hC tube pins hρ)

end QuarticField.Surface
end
