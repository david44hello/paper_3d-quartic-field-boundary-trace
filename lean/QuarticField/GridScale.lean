-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridCutBounds
public import QuarticField.ProjectedMoment
public import QuarticField.NetRisk
public import QuarticField.CoupledDrift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.GridScale
open Inputs Surface GridSurface GridCutBounds

variable {D : Set Space} {p : Parameters} {s : ℕ} {R₀ r C : ℝ}

/-- Extend the list by zero outside its index set. -/
def tests {m : ℕ} (g : Fin m → Test) (i : ℕ) : Test :=
  if hi : i < m then g ⟨i,hi⟩ else 0

theorem tests_val {m : ℕ} (g : Fin m → Test) (i : Fin m) : tests g i.val = g i := by
  rw [tests,dite_eq_left i.isLt]

def imageCost (M : ℕ) (area a d T : ℝ) : ℝ :=
  (M : ℝ) * Real.sqrt area *
    CoupledDrift.imageFactor (d*a/8) (Real.sqrt (2*T)) T

def error (M : ℕ) (area a d T K k : ℝ) : ℝ :=
  (2 * NetRisk.cost M a d area + 2 * imageCost M area a d T ^ 2 * K) *
    k ^ (-(1/3 : ℝ))

/-- The same mesh works for every enumeration representing these bumps.
The proof uses only the functions at the selected indices, including
inside the noisy observation integral. -/
theorem control_reindex {S : Set Space} {hS : IsCompact S} {n m : ℕ}
    {g : Fin m → Test} {k K : ℝ} {hk : 0 < k}
    (hc : ProjectedMoment.Control hS p s (tests g) (Fin.val : Fin m → ℕ) hk K n)
    (f : ℕ → Test) (j : Fin m → ℕ) (hj : ∀ i, f (j i) = g i) :
    ProjectedMoment.Control hS p s f j hk K n := by
  let j₀ := (Fin.val : Fin m → ℕ)
  have hv : ProjectedMoment.factors hS s f j n = ProjectedMoment.factors hS s (tests g) j₀ n := by
    funext i
    simp only [ProjectedMoment.factors,j₀,hj,tests_val]
  have hz : JointPredictor.gridVector hS s f j n =
      JointPredictor.gridVector hS s (tests g) j₀ n := by
    funext φ i
    simp only [JointPredictor.gridVector,j₀,hj,tests_val]
  have hn (l : ℕ) (σ : Fin l ≃ PinGradient.Fixed (masses S s n)) :
      ProjectedMoment.noisySq hS f j σ hk = ProjectedMoment.noisySq hS (tests g) j₀ σ hk := by
    have he : ProjectedMoment.bumpRows σ hS f j =
        ProjectedMoment.bumpRows σ hS (tests g) j₀ := by
      funext i x
      simp only [ProjectedMoment.bumpRows,j₀,hj,tests_val]
    funext z
    rw [ProjectedMoment.noisySq,ProjectedMoment.noisySq,he]
  unfold ProjectedMoment.Control
  simp only [hv,hz,hn]
  exact hc

/-- Translate the radius in the moment theorem before quantifying over
the dependent net. No change of enumeration is required. -/
theorem moment_bound (spin : SpinInequalities) (pair : PairInequalities)
    (add : AddBonds) (dom : GaussianDomination p) (small : SmallCubes p)
    (dir : DirichletColumns) (bump : ChartMoments p)
    (hD : BoundedDomain D) (hs : frontier D ⊆ Metric.ball (0 : Space) ((side s : ℝ)/8))
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℝ) (hk : 0 < k)
      (N : SurfaceNet (frontier D) (η/(20*k)) c₀),
      ∀ᶠ n in atTop, ProjectedMoment.Control (frontier_compact hD) p s
        (tests N.b) (Fin.val : Fin N.d → ℕ) hk K n := by
  obtain ⟨K,hK,hm⟩ := ProjectedMoment.uniform spin pair add dom small dir bump hD hs hc₀
    (show 0 < η/20 by positivity)
  refine ⟨K,hK,fun k hk => ?_⟩
  rw [show η/(20*k) = η/20/k by ring]
  exact fun N => hm k hk N (tests N.b) Fin.val (tests_val N.b)

/-- The side, target and net are fixed before this common mesh bound.
All cube radii and all representations of the net share the bound. -/
structure Ready (p : Parameters) (hD : BoundedDomain D) (s n : ℕ)
    (c L U A b η c₀ T K k : ℝ) (hk : 0 < k)
    (N : SurfaceNet (frontier D) (η/(20*k)) c₀) : Prop where
  geometry : ∀ R : ℕ, AtMesh p hD s n R c L U A b η c₀ T k N
  projected : ProjectedMoment.Control (frontier_compact hD) p s (tests N.b) (Fin.val : Fin N.d → ℕ) hk K n
  total : ∑ x, masses (frontier D) s n x = (surfaceMeasure (frontier D)).real univ

theorem Ready.control {hD : BoundedDomain D} {n : ℕ} {c L U A b η c₀ T K k : ℝ}
    {hk : 0 < k} {N : SurfaceNet (frontier D) (η/(20*k)) c₀}
    (h : Ready p hD s n c L U A b η c₀ T K k hk N)
    (f : ℕ → Test) (j : Fin N.d → ℕ) (hj : ∀ i, f (j i) = N.b i) :
    ProjectedMoment.Control (frontier_compact hD) p s f j hk K n :=
  control_reindex h.projected f j hj

/-- All costs in the prefactor are independent of k. -/
theorem eventually_small (M : ℕ) (area a d T K : ℝ) :
    ∀ᶠ k : ℝ in atTop, error M area a d T K k ≤ 1/((M : ℝ)+1) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul
    (2 * NetRisk.cost M a d area + 2 * imageCost M area a d T ^ 2 * K)
  rw [mul_zero] at ht
  exact (ht.eventually_lt_const (by positivity : (0:ℝ) < 1/((M : ℝ)+1))).mono fun _ hx => hx.le

/-- Choose all uniform constants before the target. Then choose one
scale and one surface net, with no dependence on the mesh, cube radius,
or subsequent enumeration of the bumps. -/
theorem choose_scale (spin : SpinInequalities) (pair : PairInequalities) (exit : SimonLieb)
    (skel : FirstSkeleton) (add : AddBonds) (dom : GaussianDomination p)
    (small : SmallCubes p) (dir : DirichletColumns) (bump : ChartMoments p)
    (free : GreenLower) (hD : BoundedDomain D) (hne : (frontier D).Nonempty)
    (hR : frontier D ⊆ Metric.closedBall (0 : Space) R₀) (hs : 8 * (R₀ + 1) < (side s : ℝ))
    (hr : 0 < r) (hC : 0 ≤ C) (tube : TubularDistanceTaylor (frontier D) r C) :
    ∃ c L U A b η c₀ T K : ℝ, 0 < c ∧ 0 ≤ L ∧ 0 < U ∧ 0 < A ∧ 0 < b ∧
      0 < η ∧ η ≤ 1 ∧ 0 < c₀ ∧ 0 < T ∧ 0 < K ∧ 0 < a c₀ η ∧ 0 < d b η ∧
      ∀ M : ℕ, ∃ (k : ℝ) (hk : 1 ≤ k) (N : SurfaceNet (frontier D) (η/(20*k)) c₀),
        let area := (surfaceMeasure (frontier D)).real univ
        let E := NetRisk.cost M (a c₀ η) (d b η) area
        let D₀ := (M : ℝ) * Real.sqrt area * CoupledDrift.imageFactor
          (d b η * a c₀ η / 8) (Real.sqrt (2*T)) T
        (2*E + 2*D₀^2*K) * k ^ (-(1/3 : ℝ)) ≤ 1/((M : ℝ)+1) ∧
        (∀ i, 0 < JointPredictor.variance (frontier D) (N.b i)) ∧
        ∀ᶠ n in atTop, Ready p hD s n c L U A b η c₀ T K k (zero_lt_one.trans_le hk) N := by
  obtain ⟨k₀,c,L,U,A,b,η,c₀,T,hk₀,hc,hL,hU,hA,hb,hη,hη',hc₀,hT,ha,hd,hgrid⟩ :=
    grid_cut_bounds pair exit skel add dom small dir bump free hD hne hR hs hr hC tube
  have room : frontier D ⊆ Metric.ball (0 : Space) ((side s : ℝ)/8) :=
    hR.trans (Metric.closedBall_subset_ball (by linarith only [hs]))
  obtain ⟨K,hK,hproj⟩ := moment_bound spin pair add dom small dir bump hD room hc₀ hη
  have hchart : frontier D ⊆ chart s := room.trans (Metric.ball_subset_ball (by
    linarith only [(Nat.cast_nonneg (side s) : (0:ℝ) ≤ _)]))
  refine ⟨c,L,U,A,b,η,c₀,T,K,hc,hL,hU,hA,hb,hη,hη',hc₀,hT,hK,ha,hd,fun M => ?_⟩
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop k₀).and
    (eventually_small M ((surfaceMeasure (frontier D)).real univ) (a c₀ η) (d b η) T K)).exists
  obtain ⟨⟨N⟩,hg⟩ := hgrid k hk
  have hk1 := hk₀.trans hk
  refine ⟨k,hk1,N,he,?_,?_⟩
  · intro i
    have := N.pos
    exact lt_of_lt_of_le (by positivity) (N.integral_sq_lower i)
  · filter_upwards [hg N, hproj k (zero_lt_one.trans_le hk1) N,
      sum_masses hD hchart] with n hn hp hm
    exact ⟨hn,hp,hm⟩

end QuarticField.GridScale
end
