-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NetCover
public import QuarticField.Localization

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.NetCutoff
open GridSurface PinGradient Infrared
open Surface (euclideanDist euclidean_compare)

variable {S D : Set Space} {r c₀ k η R : ℝ} {s n : ℕ}

/-- Inside a nonzero bump use its centre. In the gaps keep the projection itself. -/
def representative (N : SurfaceNet S r c₀) (p : Space) : Space :=
  if h : ∃ i, N.b i p ≠ 0 then N.c h.choose else p

theorem on_bump (N : SurfaceNet S r c₀) {p : Space} {i : Fin N.d}
    (hi : N.b i p ≠ 0) : representative N p = N.c i := by
  have h : ∃ i, N.b i p ≠ 0 := ⟨i,hi⟩
  rw [representative,dite_eq_left h]
  exact congrArg N.c (by
    by_contra hne
    exact mul_ne_zero h.choose_spec hi (N.mul_eq_zero hne p))

theorem near (N : SurfaceNet S r c₀) (p : Space) :
    dist p (representative N p) ≤ r/4 := by
  unfold representative
  split
  · rename_i h
    exact N.near h.choose_spec
  · rw [dist_self]
    exact div_nonneg N.pos.le (by norm_num)

def radial (R : ℝ) (p : Space) : ℝ := max 0 (min 1 (R+4-‖p‖))

def w (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (x : Fixed (masses S s n)) : ℝ :=
  radial R (representative N (projection n s hS x.val))

/-- The mask depends on the net, not on the lattice refinement. -/
def retained (R : ℝ) (N : SurfaceNet S r c₀) : Set (Fin N.d) :=
  {i | ‖N.c i‖ < R+4}

theorem constant (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (i : Fin N.d) (x : Fixed (masses S s n)) (hx : NetCover.bump hS N s n i x ≠ 0) :
    w R hS N x = radial R (N.c i) := by
  rw [w,on_bump N (i := i) hx]

theorem unit (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (x : Fixed (masses S s n)) : w R hS N x ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem fixed_active (x : Fixed (masses S s n)) : x.val ∈ active n s S :=
  by_contra fun h => x.property (masses_inactive h)

theorem pin_distance (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (x : Fixed (masses S s n)) :
    dist (position n s x.val) (representative N (projection n s hS x.val)) ≤
      2*mesh n + r/4 :=
  (dist_triangle _ (projection n s hS x.val) _).trans
    (add_le_add (projection_spec hS (fixed_active x)).2 (near N _))

theorem off_bumps (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (x : Fixed (masses S s n)) (hx : ∀ i, NetCover.bump hS N s n i x = 0) :
    w R hS N x = radial R (projection n s hS x.val) := by
  unfold w representative
  rw [dite_eq_right (fun ⟨i,hi⟩ => hi (hx i))]

/-- Across a periodic face the two canonical lifts may be far apart,
but the difference of their norms is bounded by the torus distance. -/
theorem radial_distance (x y : Torus n s) :
    |‖position n s x‖ - ‖position n s y‖| ≤ Geometry.distance x y := by
  have coord (z : Torus n s) (a : Fin 3) :
      ‖position n s z a‖ = Geometry.axis (z a) := by
    have hz := congrArg (fun v : ℤ => (v:ℝ)) (Int.natCast_natAbs (z a).valMinAbs)
    simp only [Int.cast_abs, Int.cast_natCast] at hz
    rw [position,point,Real.norm_eq_abs,abs_mul,abs_of_pos (mesh_pos n),Geometry.axis,hz]
    rfl
  have h (a : Fin 3) : |‖position n s x a‖ - ‖position n s y a‖| ≤ Geometry.distance x y := by
    rw [coord,coord]
    have ht := Geometry.axis_sub (x a) (y a) 0
    rw [sub_zero, sub_zero] at ht
    refine ht.trans (Real.le_sqrt_of_sq_le ?_)
    exact Finset.single_le_sum (f := fun i => Geometry.axis (x i - y i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hd : 0 ≤ Geometry.distance x y := Real.sqrt_nonneg _
  have hx : ‖position n s x‖ ≤ ‖position n s y‖ + Geometry.distance x y := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    linarith only [(abs_le.mp (h a)).2,norm_le_pi_norm (position n s y) a]
  have hy : ‖position n s y‖ ≤ ‖position n s x‖ + Geometry.distance x y := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    linarith only [(abs_le.mp (h a)).1,norm_le_pi_norm (position n s x) a]
  exact abs_le.mpr ⟨by linarith only [hy], by linarith only [hx]⟩

theorem radial_diff (R : ℝ) (x y : Space) :
    |radial R x - radial R y| ≤ |‖x‖ - ‖y‖| := by
  unfold radial
  rw [max_comm 0,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem difference (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (x y : Fixed (masses S s n)) :
    |w R hS N x - w R hS N y| ≤ Geometry.distance x.val y.val + 2*(2*mesh n + r/4) := by
  let p (z : Fixed (masses S s n)) := representative N (projection n s hS z.val)
  have hd (z) : |‖position n s z.val‖ - ‖p z‖| ≤ 2*mesh n + r/4 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact pin_distance hS N z
  refine (radial_diff R (p x) (p y)).trans ?_
  rw [abs_le]
  have hxy := abs_le.mp (radial_distance x.val y.val)
  constructor <;> linarith only [(abs_le.mp (hd x)).1,(abs_le.mp (hd x)).2,
    (abs_le.mp (hd y)).1,(abs_le.mp (hd y)).2,hxy.1,hxy.2]

theorem scale (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k)) :
    2*(2*mesh n + (η/(20*k))/4) ≤ 1/k ∧ 1/k ≤ 1 := by
  have hk' := zero_lt_one.trans_le hk
  have he : 20*(η/(20*k)) ≤ 1/k := by
    rw [show 20*(η/(20*k)) = η/k by field_simp]
    exact div_le_div_of_nonneg_right hη hk'.le
  exact ⟨by linarith only [mesh_pos n,ha,he], (div_le_one hk').mpr hk⟩

theorem lipschitz (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))
    (x y : Fixed (masses S s n)) :
    |w R hS N x - w R hS N y| ≤ Geometry.distance x.val y.val + 1/k :=
  (difference R hS N x y).trans (add_le_add le_rfl (scale hk hη ha).1)

theorem radial_one {p : Space} (hp : ‖p‖ ≤ R+3) : radial R p = 1 := by
  rw [radial,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem discarded (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    {i : Fin N.d} (hi : i ∉ retained R N)
    (x : Fixed (masses S s n)) (hx : NetCover.bump hS N s n i x ≠ 0) :
    w R hS N x = 0 := by
  have h : R + 4 ≤ ‖N.c i‖ := le_of_not_gt hi
  rw [constant R hS N i x hx,radial,max_eq_left]
  exact (min_le_right _ _).trans (sub_nonpos.mpr h)

/-- Multiplication by the cutoff commutes with the mass-weighted
coordinate map, using the centre value on coordinate i. -/
theorem coordinate (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (i : Fin N.d) (v : Fixed (masses S s n) → ℝ) :
    NetCover.coordinate hS N s n i (fun x => w R hS N x * v x) =
      radial R (N.c i) * NetCover.coordinate hS N s n i v := by
  rw [NetCover.coordinate_apply,NetCover.coordinate_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : NetCover.bump hS N s n i x = 0
  · simp [hx]
  rw [constant R hS N i x hx]
  ring

section Scaled
variable (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))

include hk hη ha in
theorem pin_near (x : Fixed (masses S s n)) :
    dist (position n s x.val) (representative N (projection n s hS x.val)) ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := scale hk hη ha
  exact (pin_distance hS N x).trans (by linarith only [h₁,h₂])

include hk hη ha in
theorem one_of_norm (x : Fixed (masses S s n)) (hx : ‖position n s x.val‖ ≤ R+2) :
    w R hS N x = 1 := by
  apply radial_one
  have ht := dist_triangle (representative N (projection n s hS x.val)) (position n s x.val) 0
  rw [dist_zero_right, dist_zero_right, dist_comm _ (position n s x.val)] at ht
  linarith only [ht,hx,pin_near hS N hk hη ha x]

private theorem cube_norm {M : ℕ} {u : Site} (hu : u ∈ cube n M) :
    ‖point n u‖ < (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst M
    rw [cube,Finset.mem_Icc] at hu
    have hc := (hu.1 (0 : Fin 3)).trans (hu.2 (0 : Fin 3))
    norm_num at hc
  · exact (mem_cube h u).mp hu

include hk hη ha in
theorem one_on_cube {M : ℕ} (x : Fixed (masses S s n))
    (hx : Critical.coord x.val ∈ cube n M) : w (M : ℝ) hS N x = 1 :=
  one_of_norm hS N hk hη ha x ((cube_norm hx).le.trans (le_add_of_nonneg_right zero_le_two))

include hk hη ha in
/-- Membership via the lattice embedding, including the vacuous zero cube. -/
theorem one_on_wrapped_cube {M : ℕ} (hs : (M : ℝ) ≤ (side s : ℝ)/2)
    (x : Fixed (masses S s n)) {u : Site} (hu : u ∈ cube n M)
    (hx : Critical.wrap n s u = x.val) : w (M : ℝ) hS N x = 1 := by
  have h : point n u ∈ chart s := by
    rw [chart,Metric.mem_ball,dist_zero_right]
    exact (cube_norm hu).trans_le hs
  apply one_on_cube hS N hk hη ha
  rwa [← hx,position_wrap h]

include hk hη in
theorem retained_support {i : Fin N.d} (hi : i ∈ retained R N) :
    tsupport (N.b i) ⊆ Metric.ball 0 (R+6) := by
  have hk' := zero_lt_one.trans_le hk
  have hr : η/(20*k) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : ‖N.c i‖ < R+4 := hi
  rw [N.tsupport_eq]
  intro y hy
  rw [Metric.mem_ball]
  refine (dist_triangle _ (N.c i) _).trans_lt ?_
  rw [dist_zero_right]
  linarith only [Metric.mem_closedBall.mp hy,hr,hc]

include hk hη ha in
theorem retained_pin {i : Fin N.d} (hi : i ∈ retained R N)
    (x : Fixed (masses S s n)) (hx : NetCover.bump hS N s n i x ≠ 0) :
    position n s x.val ∈ Metric.ball 0 (R+5) := by
  have hc : ‖N.c i‖ < R+4 := hi
  have hd := pin_near hS N hk hη ha x
  rw [on_bump N (i := i) hx] at hd
  rw [Metric.mem_ball]
  refine (dist_triangle _ (N.c i) _).trans_lt ?_
  rw [dist_zero_right]
  linarith only [hc,hd]

include hk hη in
theorem zero_of_not_supported {i : Fin N.d} (hi : ¬ tsupport (N.b i) ⊆ Metric.ball 0 (R+6))
    (x : Fixed (masses S s n)) (hx : NetCover.bump hS N s n i x ≠ 0) :
    w R hS N x = 0 :=
  discarded R hS N (fun h => hi (retained_support N hk hη h)) x hx

include hk hη ha in
/-- A retained bump sees only the original frontier, and the projection
onto the completion minimizes Euclidean distance to that frontier.
The conclusion allows tied minimizers. -/
theorem retained_projection
    (agree : ∀ y ∈ Metric.ball (0 : Space) (R+6), y ∈ S ↔ y ∈ frontier D)
    {i : Fin N.d} (hi : i ∈ retained R N)
    (x : Fixed (masses S s n)) (hx : NetCover.bump hS N s n i x ≠ 0) :
    let p := projection n s hS x.val
    p ∈ frontier D ∧ ∀ y ∈ frontier D,
      euclideanDist (position n s x.val) p ≤ euclideanDist (position n s x.val) y := by
  intro p
  obtain ⟨hp,hd⟩ := projection_spec_E hS (fixed_active x)
  have hnear (y : Space) (hy : euclideanDist (position n s x.val) y ≤ 2*mesh n) :
      y ∈ Metric.ball (0 : Space) (R+6) := by
    have hpos := Metric.mem_ball.mp (retained_pin hS N hk hη ha hi x hx)
    obtain ⟨h₁,h₂⟩ := scale hk hη ha
    rw [Metric.mem_ball]
    refine (dist_triangle _ (position n s x.val) _).trans_lt ?_
    rw [dist_comm y]
    linarith only [hpos,h₁,h₂,(euclidean_compare _ _).1.trans hy,N.pos]
  refine ⟨(agree p (hnear p hd)).mp hp,fun y hy => ?_⟩
  by_cases h : euclideanDist (position n s x.val) y ≤ 2*mesh n
  · exact (projection_min hS ⟨p,hp⟩ x.val).2 y ((agree y (hnear y h)).mpr hy)
  exact hd.trans (le_of_not_ge h)

include hk hη in
/-- One mask for every mesh and side. A retained bump has its full
closed support inside the ball, and all discarded bump values are
annihilated by the multiplier. -/
theorem exists_mask (R : ℝ) :
    ∃ keep : Set (Fin N.d),
      (∀ i ∈ keep, tsupport (N.b i) ⊆ Metric.ball 0 (R+6)) ∧
      ∀ s n : ℕ, mesh n ≤ η/(20*k) →
        (∀ i ∈ keep, ∀ x : Fixed (masses S s n), NetCover.bump hS N s n i x ≠ 0 →
          position n s x.val ∈ Metric.ball 0 (R+5)) ∧
        (∀ i ∉ keep, ∀ x : Fixed (masses S s n), NetCover.bump hS N s n i x ≠ 0 →
          w R hS N x = 0) :=
  ⟨retained R N,fun _ hi => retained_support N hk hη hi,fun _ _ h =>
    ⟨fun _ hi => retained_pin hS N hk hη h hi,fun _ hi => discarded R hS N hi⟩⟩

end Scaled

/-- Deleting the discarded coordinates leaves the cutoff applied to a
linear combination of the bumps unchanged, for arbitrary coefficients. -/
theorem keep_sum (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S r c₀)
    (v : Fin N.d → ℝ) (x : Fixed (masses S s n)) :
    w R hS N x * (∑ i, (retained R N).indicator v i * NetCover.bump hS N s n i x) =
      w R hS N x * (∑ i, v i * NetCover.bump hS N s n i x) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ retained R N
  · rw [indicator_of_mem hi]
  by_cases hx : NetCover.bump hS N s n i x = 0
  · simp [hx]
  simp [discarded R hS N hi x hx]

open Surface NoisyResponse

/-- The weighted second moment on the nonzero pins. The two input
row bounds are stated on the original torus at nonzero-mass sites. -/
theorem cutoff_moment (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))
    {H : Torus n s → Torus n s → ℝ} {A B : ℝ}
    (hn : ∀ i j, 0 ≤ H i j)
    (hr : ∀ i, masses S s n i ≠ 0 → row (masses S s n) H i ≤ A)
    (ht : ∀ i, masses S s n i ≠ 0 →
      (∑ j, masses S s n j * H i j * Geometry.distance i j ^ 2) ≤ B)
    (x : Fixed (masses S s n)) :
    let m := masses S s n
    row (onPins m m) (Surface.second (w R hS N) (onPairs m H)) x ≤ 2 * (B + (1/k)^2 * A) := by
  intro m
  have hrow (i : Fixed m) : row (onPins m m) (onPairs m H) i ≤ A :=
    (row_onPins m H i).ge.trans (hr i.val i.property)
  have hmoment (i : Fixed m) :
      (∑ j : Fixed m, onPins m m j * (Geometry.distance i.val j.val ^ 2 * onPairs m H i j)) ≤ B := by
    have h := ht i.val i.property
    rw [sum_onPins m _ (fun j hj => by change masses S s n j = 0 at hj; simp [hj])] at h
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun j _ => by unfold onPins onPairs m; ring
  have hw (i j : Fixed m) : |w R hS N i - w R hS N j| ≤
      1 * (Geometry.distance i.val j.val + 1/k) := by
    rw [one_mul]
    exact lipschitz R hS N hk hη ha i j
  simpa only [one_pow,mul_one] using Surface.cutoff_moment
    (m := onPins m m) (H := onPairs m H) (dist := fun i j => Geometry.distance i.val j.val)
    (fun i => masses_nonneg _ _ _ i.val) (fun i j => hn i.val j.val) hrow hmoment hw x

/-- If even one pin in the lifted bump lies outside the localization
ball then the cutoff vanishes on the entire lifted bump. -/
theorem zero_of_pin_outside (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))
    {i : Fin N.d} {x : Fixed (masses S s n)} (hx : NetCover.bump hS N s n i x ≠ 0)
    (hout : position n s x.val ∉ Metric.ball 0 (R+6)) :
    ∀ y : Fixed (masses S s n), NetCover.bump hS N s n i y ≠ 0 → w R hS N y = 0 := by
  apply discarded R hS N
  intro hi
  exact hout (Metric.ball_subset_ball (by linarith : R+5 ≤ R+6) (retained_pin hS N hk hη ha hi x hx))

private theorem inverse_square_le (hk : 1 ≤ k) :
    (1/k)^2 ≤ k^(-(2/3 : ℝ)) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  rw [one_div,← Real.rpow_neg_one,← Real.rpow_mul_natCast h.le]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

/-- With the row and distance moment estimates of Surface.uniform_rows, the
kernel k Gₖ restricted to the nonzero pins has row sum at most two
and cutoff moment at most 2(B+2) k^(-2/3). -/
theorem scaled_rows (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))
    (p : Parameters) (spin : Inputs.PairInequalities)
    {A B : ℝ} (large : A ≤ Real.sqrt k)
    (rows : ∀ i, masses S s n i ≠ 0 →
      row (masses S s n) (torusPair p (masses S s n) k) i ≤ 1/k + A * Real.sqrt k / k^2 ∧
      k * (∑ j, masses S s n j * torusPair p (masses S s n) k i j *
        Geometry.distance j i ^ 2) ≤ B * k ^ (-(2/3 : ℝ))) :
    let m := masses S s n
    let H := fun i j => k * torusPair p m k i j
    ∀ x : Fixed m, row (onPins m m) (onPairs m H) x ≤ 2 ∧
      row (onPins m m) (Surface.second (w R hS N) (onPairs m H)) x ≤
        2 * (B+2) * k ^ (-(2/3 : ℝ)) := by
  intro m H
  have hk' := zero_lt_one.trans_le hk
  have hn (i j) : 0 ≤ H i j := mul_nonneg hk'.le (torus_nn spin p m k i j)
  have hr (i) (hi : m i ≠ 0) : row m H i ≤ 2 := by
    have hrow := (rows i hi).1.trans (row_two k hk' large)
    calc
      _ = k * row m (torusPair p m k) i := by
        rw [row,row,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by unfold H; ring
      _ ≤ k * (2/k) := mul_le_mul_of_nonneg_left hrow hk'.le
      _ = 2 := mul_div_cancel₀ _ hk'.ne'
  have ht (i) (hi : m i ≠ 0) :
      (∑ j, m j * H i j * Geometry.distance i j ^ 2) ≤ B * k ^ (-(2/3 : ℝ)) := by
    refine le_trans (le_of_eq ?_) (rows i hi).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Geometry.distance_symm j i]
    unfold H m
    ring
  intro x
  refine ⟨(row_onPins m H x).ge.trans (hr _ x.property),
    (cutoff_moment R hS N hk hη ha hn hr ht x).trans ?_⟩
  linarith only [inverse_square_le hk]

/-- The squared operator bounds on the actual nonzero pins for every
kernel dominated in absolute value by k Gₖ. -/
theorem commutators (R : ℝ) (hS : IsCompact S) (N : SurfaceNet S (η/(20*k)) c₀)
    (hk : 1 ≤ k) (hη : η ≤ 1) (ha : mesh n ≤ η/(20*k))
    (p : Parameters) (spin : Inputs.PairInequalities)
    {A B : ℝ} (large : A ≤ Real.sqrt k) (hB : 0 ≤ B)
    (rows : ∀ i, masses S s n i ≠ 0 →
      row (masses S s n) (torusPair p (masses S s n) k) i ≤ 1/k + A * Real.sqrt k / k^2 ∧
      k * (∑ j, masses S s n j * torusPair p (masses S s n) k i j *
        Geometry.distance j i ^ 2) ≤ B * k ^ (-(2/3 : ℝ))) :
    let m := masses S s n
    let μ := onPins m m
    let W := w (s := s) (n := n) R hS N
    let T := 2 * (B+2) * k ^ (-(2/3 : ℝ))
    ∀ L : Fixed m → Fixed m → ℝ,
      (∀ i j, |L i j| ≤ k * torusPair p m k i.val j.val) → ∀ v : Fixed m → ℝ,
      square μ (act μ L v) ≤ 2^2 * square μ v ∧
      square μ (act μ (comm W L) v) ≤ 2*T * square μ v ∧
      square μ (act μ (comm W (comm W L)) v) ≤ T^2 * square μ v := by
  intro m μ W T L hL v
  have hh := scaled_rows R hS N hk hη ha p spin large rows
  have hk' := zero_lt_one.trans_le hk
  refine Surface.cutoff_bounds (H := onPairs m (fun i j => k * torusPair p m k i j))
    (fun i => masses_nonneg _ _ _ i.val) zero_le_two (by positivity)
    ?_ hL (fun i => (hh i).1) (fun i => (hh i).2) v
  intro i j
  exact congrArg (k * ·) (torus_symm p m k i.val j.val)

end QuarticField.NetCutoff
end
