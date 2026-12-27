-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridRows
public import QuarticField.NetCutoff

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical
namespace QuarticField.GridCutBounds
open GridSurface PinGradient Surface NoisyResponse Inputs

variable {D : Set Space} {s n : ℕ} {p : Parameters} {R₀ r C : ℝ}

def a (c₀ η : ℝ) : ℝ := (c₀ / 64) * η ^ 2 / 800
def d (b η : ℝ) : ℝ := b / η

/-- The masses, kernel, coordinates and multiplication operator all use
the same lattice, projection, and net. R is the inner cube radius. -/
structure AtMesh (p : Parameters) (hD : BoundedDomain D) (s n R : ℕ)
    (c L U A b η c₀ M k : ℝ) (N : SurfaceNet (frontier D) (η/(20*k)) c₀) : Prop where
  one_le_k : 1 ≤ k
  eta_le : η ≤ 1
  moment_nonneg : 0 ≤ M
  fine : mesh n ≤ η/(20*k)
  large : A ≤ Real.sqrt k
  gain : (8*A / (d b η * a c₀ η))^2 ≤ k
  layer : Layer (masses (frontier D) s n) (gridRho (frontier D) s n) c L
  support : ∀ i, masses (frontier D) s n i ≠ 0 ↔ i ∈ active n s (frontier D)
  collar : ∀ u, (∑ x, weight (gridRho (frontier D) s n) x *
    dirichlet p (masses (frontier D) s n) x u) ≤ U * gridRho (frontier D) s n u
  rows :
    let m := masses (frontier D) s n
    let G := torusPair p m k
    ∀ i, m i ≠ 0 → row m G i ≤ 1/k + A * Real.sqrt k / k^2 ∧ row m G i ≤ 2/k
  distance_moment :
    let m := masses (frontier D) s n
    ∀ i, m i ≠ 0 → k * (∑ j, m j * torusPair p m k i j * Geometry.distance j i ^ 2) ≤
      M * k ^ (-(2/3 : ℝ))
  lower : ∀ x y : Torus n s, Geometry.distance x y + mesh n ≤ η/k →
    b / (Geometry.distance x y + mesh n) ≤ torusPair p (masses (frontier D) s n) k x y
  cover :
    let m := masses (frontier D) s n
    SoftHessian.Cover m (torusPair p m k) k (a c₀ η) (d b η)
      (NetCover.bump (frontier_compact hD) N s n)
  disjoint : ∀ i j, i ≠ j → ∀ x, NetCover.bump (frontier_compact hD) N s n i x *
    NetCover.bump (frontier_compact hD) N s n j x = 0
  square_pos :
    let m := masses (frontier D) s n
    ∀ i, 0 < ∑ x : Fixed m, m x.val * NetCover.bump (frontier_compact hD) N s n i x ^ 2
  cutoff_unit : ∀ x : Fixed (masses (frontier D) s n),
    NetCutoff.w R (frontier_compact hD) N x ∈ Icc 0 1
  scaled :
    let m := masses (frontier D) s n
    let H := onPairs m (fun i j => k * torusPair p m k i j)
    ∀ x : Fixed m, row (onPins m m) H x ≤ 2 ∧
      row (onPins m m) (Surface.second (NetCutoff.w R (frontier_compact hD) N) H) x ≤
        M * k ^ (-(2/3 : ℝ))
  constant : ∀ i x, NetCover.bump (frontier_compact hD) N s n i x ≠ 0 →
    NetCutoff.w R (frontier_compact hD) N x = NetCutoff.radial R (N.c i)
  one : ∀ x : Fixed (masses (frontier D) s n), Critical.coord x.val ∈ cube n R →
    NetCutoff.w R (frontier_compact hD) N x = 1
  zero : ∀ i ∉ NetCutoff.retained R N, ∀ x, NetCover.bump (frontier_compact hD) N s n i x ≠ 0 →
    NetCutoff.w R (frontier_compact hD) N x = 0
  retained : ∀ i ∈ NetCutoff.retained R N, tsupport (N.b i) ⊆ Metric.ball 0 ((R:ℝ)+6)
  retained_pin : ∀ i ∈ NetCutoff.retained R N, ∀ x,
    NetCover.bump (frontier_compact hD) N s n i x ≠ 0 →
      Infrared.position n s x.val ∈ Metric.ball 0 ((R:ℝ)+5)

/-- The threshold covers the range of the row estimates, the row bound
by two after multiplication by k, and the positive fibre gain. -/
def start (k₁ A b η c₀ : ℝ) :=
  max (max 1 k₁) (max (A^2) ((8*A / (d b η * a c₀ η))^2))

/-- A common choice of constants for all large k. Shrinking the contact
radius preserves the pair lower bound and makes the net radius admissible.
For fixed k and net the mesh threshold works for every cutoff radius. -/
theorem grid_cut_bounds (spin : PairInequalities) (exit : SimonLieb)
    (skel : FirstSkeleton) (add : AddBonds) (dom : GaussianDomination p)
    (small : SmallCubes p) (dir : DirichletColumns) (bump : ChartMoments p)
    (free : GreenLower) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ k₀ c L U A b η c₀ M : ℝ, 1 ≤ k₀ ∧ 0 < c ∧ 0 ≤ L ∧ 0 < U ∧ 0 < A ∧
      0 < b ∧ 0 < η ∧ η ≤ 1 ∧ 0 < c₀ ∧ 0 < M ∧ 0 < a c₀ η ∧ 0 < d b η ∧
      ∀ k ≥ k₀, Nonempty (SurfaceNet (frontier D) (η/(20*k)) c₀) ∧
        ∀ N : SurfaceNet (frontier D) (η/(20*k)) c₀,
          ∀ᶠ n in atTop, ∀ R : ℕ, AtMesh p hD s n R c L U A b η c₀ M k N := by
  obtain ⟨c,L,U,k₁,A,B,b,η₁,hc,hL,hU,_,hA,hB,hb,hη₁,geom,rows⟩ :=
    grid_rows spin exit skel add dom small dir bump free hD hne hR hs hr hC tube
  obtain ⟨c₀,δ,hc₀,hδ,net⟩ := SurfaceNet.frontier_nets hD
  obtain ⟨_,_,_,_,_,_,support⟩ := grid_geometry hD hne hR hs
  let η := min η₁ (min 1 δ)
  have hη : 0 < η := lt_min hη₁ (lt_min one_pos hδ)
  have hη' : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let M := 2 * (B + 2)
  have hM : 0 < M := by unfold M; positivity
  have hBM : B ≤ M := by unfold M; linarith
  refine ⟨start k₁ A b η c₀,c,L,U,A,b,η,c₀,M,le_max_of_le_left (le_max_left _ _),
    hc,hL,hU,hA,hb,hη,hη',hc₀,hM,by unfold a; positivity,by unfold d; positivity,?_⟩
  intro k hk
  obtain ⟨⟨hk1,hk₁⟩,hAsq,hgain⟩ := show
      (1 ≤ k ∧ k₁ ≤ k) ∧ A^2 ≤ k ∧ (8*A / (d b η * a c₀ η))^2 ≤ k by
    simpa only [start,max_le_iff] using hk
  have hk' := zero_lt_one.trans_le hk1
  have hlarge := Real.le_sqrt_of_sq_le hAsq
  have ht : 0 < η/(20*k) := by positivity
  have hδ' : η/(20*k) ≤ δ :=
    (div_le_self hη.le (by linarith only [hk1] : 1 ≤ 20*k)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨net _ ht hδ',fun N => ?_⟩
  have lower : ∀ᶠ n in atTop, ∀ x y : Torus n s, Geometry.distance x y + mesh n ≤ η/k →
      b / (Geometry.distance x y + mesh n) ≤ torusPair p (masses (frontier D) s n) k x y := by
    filter_upwards [rows k hk₁] with n hn
    exact fun x y hxy => hn.2 x y (hxy.trans (div_le_div_of_nonneg_right (min_le_left _ _) hk'.le))
  have cov := NetCover.torus_cover p hD hR hs hη hk' hb.le hc₀ N lower
  filter_upwards [geom, support, rows k hk₁, lower, cov, Cut.mesh_small.eventually_lt_const ht]
    with n hn hsup hrow hlower hcov ha
  let m := masses (frontier D) s n
  let G := torusPair p m k
  have row' (i) (hi : m i ≠ 0) :
      row m G i ≤ 1/k + A * Real.sqrt k / k^2 ∧
      k * (∑ j, m j * G i j * Geometry.distance j i ^ 2) ≤ B * k ^ (-(2/3 : ℝ)) :=
    hrow.1 i ((hsup.2.1 i).mp hi)
  intro R
  have hS := frontier_compact hD
  exact {
    one_le_k := hk1
    eta_le := hη'
    moment_nonneg := hM.le
    fine := ha.le
    large := hlarge
    gain := hgain
    layer := hn.1
    support := hsup.2.1
    collar := hn.2
    rows := fun i hi => ⟨(row' i hi).1,(row' i hi).1.trans (row_two k hk' hlarge)⟩
    distance_moment := fun i hi =>
      (row' i hi).2.trans (mul_le_mul_of_nonneg_right hBM (by positivity))
    lower := hlower
    cover := hcov.1
    disjoint := hcov.2.1
    square_pos := hcov.2.2
    cutoff_unit := NetCutoff.unit R hS N
    scaled := NetCutoff.scaled_rows R hS N hk1 hη' ha.le p spin hlarge row'
    constant := NetCutoff.constant R hS N
    one := NetCutoff.one_on_cube hS N hk1 hη' ha.le
    zero := fun _ hi => NetCutoff.discarded R hS N hi
    retained := fun _ hi => NetCutoff.retained_support N hk1 hη' hi
    retained_pin := fun _ hi => NetCutoff.retained_pin hS N hk1 hη' ha.le hi
  }

namespace AtMesh
variable {R : ℕ} {c L U A b η c₀ M k : ℝ} {hD : BoundedDomain D}
  {N : SurfaceNet (frontier D) (η/(20*k)) c₀}

/-- Squared operator bounds with the same moment constant as the
geometric data, for any kernel dominated by the scaled pair function. -/
theorem commutators (h : AtMesh p hD s n R c L U A b η c₀ M k N) :
    let m := masses (frontier D) s n
    let μ := onPins m m
    let W := NetCutoff.w (s := s) (n := n) R (frontier_compact hD) N
    let T := M * k ^ (-(2/3 : ℝ))
    ∀ J : Fixed m → Fixed m → ℝ,
      (∀ i j, |J i j| ≤ k * torusPair p m k i.val j.val) → ∀ v : Fixed m → ℝ,
      square μ (act μ J v) ≤ 2^2 * square μ v ∧
      square μ (act μ (comm W J) v) ≤ 2*T * square μ v ∧
      square μ (act μ (comm W (comm W J)) v) ≤ T^2 * square μ v := by
  intro m μ W T J hJ v
  have hT : 0 ≤ T := mul_nonneg h.moment_nonneg (Real.rpow_nonneg
    (zero_le_one.trans h.one_le_k) _)
  exact Surface.cutoff_bounds (H := onPairs m (fun i j => k * torusPair p m k i j))
    (fun i => masses_nonneg _ _ _ i.val) zero_le_two hT
    (fun i j => congrArg (k * ·) (torus_symm p m k i.val j.val)) hJ
    (fun i => (h.scaled i).1) (fun i => (h.scaled i).2) v

/-- For a completed domain the retained pins project to Euclidean nearest
points on the original frontier. -/
theorem original_projection (h : AtMesh p hD s n R c L U A b η c₀ M k N)
    {E : Set Space}
    (agree : ∀ y ∈ Metric.ball (0 : Space) ((R:ℝ)+6), y ∈ frontier D ↔ y ∈ frontier E)
    {i : Fin N.d} (hi : i ∈ NetCutoff.retained R N)
    (x : Fixed (masses (frontier D) s n)) (hx : NetCover.bump (frontier_compact hD) N s n i x ≠ 0) :
    let z := projection n s (frontier_compact hD) x.val
    z ∈ frontier E ∧ ∀ y ∈ frontier E,
      euclideanDist (Infrared.position n s x.val) z ≤ euclideanDist (Infrared.position n s x.val) y :=
  NetCutoff.retained_projection (frontier_compact hD) N h.one_le_k h.eta_le h.fine agree hi x hx

end AtMesh

end QuarticField.GridCutBounds
end
