-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.AreaLower
public import QuarticField.AreaSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

/-- A separated set of centres covering the surface at radius r.
Only the inner balls carry a required area bound. The associated smooth
tests are defined by `SurfaceNet.b` below. -/
structure SurfaceNet (S : Set Space) (r c₀ : ℝ) where
  d : ℕ
  c : Fin d → Space
  mem : ∀ i, c i ∈ S
  separated : ∀ ⦃i j⦄, i ≠ j → r ≤ dist (c i) (c j)
  cover : ∀ x ∈ S, ∃ i, dist x (c i) ≤ r
  pos : 0 < r
  finite : IsFiniteMeasure (surfaceMeasure S)
  inner_area : ∀ i, c₀ * r ^ 2 / 64 ≤ (surfaceMeasure S).real (Metric.ball (c i) (r / 8))

namespace SurfaceNet
variable {S : Set Space} {r c₀ δ : ℝ}

/-- Maximality gives the cover. Compactness makes a separated family finite
by injecting it into a finite cover by open balls of half the radius. -/
theorem centers (hS : IsCompact S) (hr : 0 < r) :
    ∃ (d : ℕ) (c : Fin d → Space), (∀ i, c i ∈ S) ∧
      (∀ ⦃i j⦄, i ≠ j → r ≤ dist (c i) (c j)) ∧
      ∀ x ∈ S, ∃ i, dist x (c i) ≤ r := by
  let P : Set (Set Space) := {A | A ⊆ S ∧ A.Pairwise (fun x y => r ≤ dist x y)}
  have step : ∀ T ⊆ P, IsChain (· ⊆ ·) T → ∃ U ∈ P, ∀ A ∈ T, A ⊆ U := by
    intro T hT hchain
    refine ⟨⋃₀ T, ⟨sUnion_subset fun A hA => (hT hA).1, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
    intro x hx y hy hne
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨B, hB, hy⟩ := mem_sUnion.mp hy
    by_cases he : A = B
    · subst B
      exact (hT hA).2 hx hy hne
    rcases hchain hA hB he with h | h
    · exact (hT hB).2 (h hx) hy hne
    · exact (hT hA).2 hx (h hy) hne
  obtain ⟨A, hA, hmax⟩ := zorn_subset P step
  have cover : ∀ x ∈ S, ∃ y ∈ A, dist x y ≤ r := by
    intro x hx
    by_contra! h
    have hins : insert x A ∈ P := by
      refine ⟨insert_subset hx hA.1, pairwise_insert.mpr ⟨hA.2, ?_⟩⟩
      intro y hy _
      exact ⟨(h y hy).le, by rw [dist_comm]; exact (h y hy).le⟩
    have hxA : x ∈ A := hmax hins (subset_insert x A) (mem_insert x A)
    exact (h x hxA).not_ge (by simpa using hr.le)
  obtain ⟨T, _, hT, ht⟩ := hS.finite_cover_balls (half_pos hr)
  have hc : ∀ x : A, ∃ y : T, dist x.val y.val < r / 2 := by
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (hA.1 x.property))
    obtain ⟨hmem, hball⟩ := mem_iUnion.mp hy
    exact ⟨⟨y, hmem⟩, Metric.mem_ball.mp hball⟩
  choose g hg using hc
  have hi : Function.Injective g := by
    intro x y he
    by_contra hne
    have hsep := hA.2 x.property y.property (fun h => hne (Subtype.ext h))
    have hx := hg x
    rw [he] at hx
    have hy := hg y
    rw [dist_comm] at hy
    linarith [dist_triangle x.val (g y).val y.val]
  have := hT.fintype
  have := Fintype.ofInjective g hi
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, fun i => (e i).val, fun i => hA.1 (e i).property, ?_, ?_⟩
  · intro i j hij
    exact hA.2 (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨y, hy, hd⟩ := cover x hx
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hd

theorem exists_net (hS : IsCompact S) (hfin : IsFiniteMeasure (surfaceMeasure S))
    (lower : ∀ x ∈ S, ∀ u : ℝ, 0 < u → u ≤ δ →
      c₀ * u ^ 2 ≤ (surfaceMeasure S).real (Metric.ball x u))
    (hr : 0 < r) (hδ : r ≤ δ) : Nonempty (SurfaceNet S r c₀) := by
  obtain ⟨d, c, hm, hs, hc⟩ := centers hS hr
  refine ⟨⟨d, c, hm, hs, hc, hr, hfin, fun i => ?_⟩⟩
  exact (show c₀ * r ^ 2 / 64 = c₀ * (r / 8) ^ 2 by ring).trans_le
    (lower (c i) (hm i) _ (by positivity) (by linarith))

theorem frontier_nets {D : Set Space} (hD : BoundedDomain D) :
    ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      Nonempty (SurfaceNet (frontier D) r c₀) := by
  have hS := hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨A, _, area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨c, δ, hc, hδ, lower⟩ := AreaLower.surface_lower_bounded hD
  exact ⟨c, δ, hc, hδ, fun _ hr hu =>
    exists_net hS (AreaSplit.finite_surface hS area) lower hr hu⟩

variable (N : SurfaceNet S r c₀)

theorem dim_zero_iff : N.d = 0 ↔ S = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i, _⟩ := N.cover x hx
    have := i.isLt
    omega
  · intro h
    by_contra hn
    have hm := N.mem ⟨0, Nat.pos_of_ne_zero hn⟩
    exact Set.ne_empty_iff_nonempty.mpr ⟨_, hm⟩ h

/-- The net covers at radius r. Its test supports deliberately use only
a quarter of that radius so that even their closures are disjoint. -/
def bump (i : Fin N.d) : ContDiffBump (N.c i) :=
  ⟨r / 8, r / 4, by linarith [N.pos], by linarith [N.pos]⟩

def b (i : Fin N.d) : Test :=
  ⟨N.bump i, (N.bump i).contDiff, (N.bump i).hasCompactSupport, fun _ _ => trivial⟩

theorem nonneg (i : Fin N.d) (x : Space) : 0 ≤ N.b i x := (N.bump i).nonneg

theorem le_one (i : Fin N.d) (x : Space) : N.b i x ≤ 1 := (N.bump i).le_one

theorem plateau (i : Fin N.d) {x : Space} (hx : dist x (N.c i) ≤ r / 8) :
    N.b i x = 1 :=
  (N.bump i).one_of_mem_closedBall (Metric.mem_closedBall.mpr hx)

theorem support_eq (i : Fin N.d) :
    Function.support (N.b i) = Metric.ball (N.c i) (r / 4) :=
  (N.bump i).support_eq

theorem tsupport_eq (i : Fin N.d) :
    tsupport (N.b i) = Metric.closedBall (N.c i) (r / 4) :=
  (N.bump i).tsupport_eq

theorem near {i : Fin N.d} {x : Space} (hx : N.b i x ≠ 0) :
    dist x (N.c i) ≤ r / 4 := by
  have h : x ∈ Function.support (N.b i) := hx
  rw [N.support_eq, Metric.mem_ball] at h
  exact h.le

theorem disjoint {i j : Fin N.d} (hij : i ≠ j) :
    Disjoint (tsupport (N.b i)) (tsupport (N.b j)) := by
  rw [N.tsupport_eq, N.tsupport_eq]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rw [Metric.mem_closedBall, dist_comm] at hx
  rw [Metric.mem_closedBall] at hy
  linarith [dist_triangle (N.c i) x (N.c j), N.separated hij, N.pos]

theorem mul_eq_zero {i j : Fin N.d} (hij : i ≠ j) (x : Space) : N.b i x * N.b j x = 0 := by
  by_cases hi : N.b i x = 0
  · rw [hi, zero_mul]
  have hj : N.b j x = 0 := by
    by_contra h
    exact Set.disjoint_left.mp (N.disjoint hij) (subset_tsupport _ hi) (subset_tsupport _ h)
  rw [hj, mul_zero]

theorem sum_le_one (x : Space) : ∑ i, N.b i x ≤ 1 := by
  by_cases h : ∀ i, N.b i x = 0
  · simp [h]
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji =>
    (_root_.mul_eq_zero.mp (N.mul_eq_zero hji x)).resolve_right hi)]
  exact N.le_one i x

theorem integrable_pow (i : Fin N.d) (k : ℕ) :
    Integrable (fun x => N.b i x ^ k) (surfaceMeasure S) := by
  have := N.finite
  refine (integrable_const (1 : ℝ)).mono'
    ((N.b i).continuous.pow k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (N.nonneg i x) k)]
  exact pow_le_one₀ (N.nonneg i x) (N.le_one i x)

theorem integrable (i : Fin N.d) : Integrable (N.b i) (surfaceMeasure S) := by
  simpa only [pow_one] using N.integrable_pow i 1

/-- Every nonnegative integer power is one on the same inner ball. -/
theorem integral_pow_lower (i : Fin N.d) (k : ℕ) :
    c₀ * r ^ 2 / 64 ≤ ∫ x, N.b i x ^ k ∂surfaceMeasure S := by
  have := N.finite
  refine (N.inner_area i).trans ?_
  rw [← integral_indicator_one measurableSet_ball]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_ball)
    (N.integrable_pow i k) (fun x => ?_)
  by_cases h : x ∈ Metric.ball (N.c i) (r / 8)
  · rw [Set.indicator_of_mem h, N.plateau i (Metric.mem_ball.mp h).le, one_pow]
    exact le_rfl
  · rw [Set.indicator_of_notMem h]
    exact pow_nonneg (N.nonneg i x) k

theorem integral_lower (i : Fin N.d) :
    c₀ * r ^ 2 / 64 ≤ ∫ x, N.b i x ∂surfaceMeasure S := by
  simpa only [pow_one] using N.integral_pow_lower i 1

theorem integral_sq_lower (i : Fin N.d) :
    c₀ * r ^ 2 / 64 ≤ ∫ x, N.b i x ^ 2 ∂surfaceMeasure S :=
  N.integral_pow_lower i 2

/-- The number of observable coordinates is controlled by the total area. -/
theorem card_bound :
    (N.d : ℝ) * (c₀ * r ^ 2 / 64) ≤ (surfaceMeasure S).real univ := by
  have := N.finite
  have hi (i : Fin N.d) (_ : i ∈ Finset.univ) := N.integrable i
  calc
    _ = ∑ _i : Fin N.d, c₀ * r ^ 2 / 64 := by simp
    _ ≤ ∑ i, ∫ x, N.b i x ∂surfaceMeasure S :=
      Finset.sum_le_sum fun i _ => N.integral_lower i
    _ = ∫ x, ∑ i, N.b i x ∂surfaceMeasure S := (integral_finsetSum _ hi).symm
    _ ≤ ∫ _ : Space, (1 : ℝ) ∂surfaceMeasure S :=
      integral_mono (integrable_finsetSum _ hi) (integrable_const _) N.sum_le_one
    _ = _ := by simp [integral_const]

/-- Even a point in a gap between supports is close to the whole support
of one test. This is the covering property for conditioning on the bumps. -/
theorem cover_support {x : Space} (hx : x ∈ S) :
    ∃ i : Fin N.d, ∀ y ∈ tsupport (N.b i), dist x y ≤ 5 * r / 4 := by
  obtain ⟨i, hi⟩ := N.cover x hx
  refine ⟨i, fun y hy => ?_⟩
  rw [N.tsupport_eq, Metric.mem_closedBall, dist_comm] at hy
  linarith [dist_triangle x (N.c i) y]

/-- If the centres and coordinates are evaluated after projection, only
the two distances to the original sites enter the extra error. -/
theorem cover_projected {x p : Space} (hp : p ∈ S) {a : ℝ} (hx : dist x p ≤ 2 * a) :
    ∃ i : Fin N.d, ∀ y q : Space, dist y q ≤ 2 * a → N.b i q ≠ 0 →
      dist x y + a ≤ 5 * r / 4 + 5 * a := by
  obtain ⟨i, hi⟩ := N.cover_support hp
  refine ⟨i, fun y q hy hq => ?_⟩
  rw [dist_comm] at hy
  linarith [hi q (subset_tsupport _ hq), dist_triangle x p q, dist_triangle x q y]

section Sampling
open SharpEnergy
variable {J : Type*} {l : Filter J} {I : J → Type*} [∀ n, Fintype (I n)]
  {p : ∀ n, I n → Space} {m : ∀ n, I n → ℝ}

/-- The normalization and the diagonal Gram entry converge by testing
the projected mass with powers of a single continuous function. -/
theorem mass_tendsto
    (weak : ∀ g : C(Space, ℝ), Tendsto (fun n => (atoms (p n) (m n)).eval g)
      l (𝓝 (∫ x, g x ∂surfaceMeasure S))) (i : Fin N.d) (k : ℕ) :
    Tendsto (fun n => ∑ j, m n j * N.b i (p n j) ^ k)
      l (𝓝 (∫ x, N.b i x ^ k ∂surfaceMeasure S)) := by
  have h := weak ⟨fun x => N.b i x ^ k, (N.b i).continuous.pow k⟩
  simp only [atoms_eval] at h
  exact h

/-- For a fixed net both bounds hold simultaneously in all coordinates.
Use `AreaSplit.weak_projected` for the area splitting masses. -/
theorem eventually_mass_lower (hc : 0 < c₀)
    (weak : ∀ g : C(Space, ℝ), Tendsto (fun n => (atoms (p n) (m n)).eval g)
      l (𝓝 (∫ x, g x ∂surfaceMeasure S))) :
    ∀ᶠ n in l, ∀ i : Fin N.d,
      c₀ * r ^ 2 / 128 ≤ ∑ j, m n j * N.b i (p n j) ∧
      c₀ * r ^ 2 / 128 ≤ ∑ j, m n j * N.b i (p n j) ^ 2 := by
  have hr := N.pos
  have half : c₀ * r ^ 2 / 128 < c₀ * r ^ 2 / 64 := by
    linarith [show 0 < c₀ * r ^ 2 by positivity]
  refine eventually_all.mpr fun i => ?_
  have h (k : ℕ) := (N.mass_tendsto weak i k).eventually
    (lt_mem_nhds (half.trans_le (N.integral_pow_lower i k)))
  filter_upwards [h 1, h 2] with n h1 h2
  exact ⟨by simpa only [pow_one] using h1.le, h2.le⟩

theorem eventually_projected_lower [l.IsCountablyGenerated]
    (hc : 0 < c₀) (hS : IsCompact S) {A : ℝ} (area : Growth (surfaceMeasure S) A 0)
    {a : J → ℝ} (ha : Tendsto a l (𝓝 0))
    {z : ∀ n, I n → Space} {active : ∀ n, Set (I n)}
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ AreaSplit.count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n) :
    ∀ᶠ n in l, ∀ i : Fin N.d,
      c₀ * r ^ 2 / 128 ≤
        ∑ j, AreaSplit.mass (z n) (active n) (a n) S j * N.b i (p n j) ∧
      c₀ * r ^ 2 / 128 ≤
        ∑ j, AreaSplit.mass (z n) (active n) (a n) S j * N.b i (p n j) ^ 2 :=
  N.eventually_mass_lower hc (AreaSplit.weak_projected hS area ha cover proj)

end Sampling

end SurfaceNet

end QuarticField
end
