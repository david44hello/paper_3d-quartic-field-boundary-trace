-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.IRComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry Surface Inputs Threshold

theorem choose_size {n : ℕ} {δ : ℝ} (ha : mesh n ≤ δ) :
    ∃ m : ℕ, 0 < m ∧ δ ≤ mesh n * m ∧ ∀ i : Fin m, extent n (m+i.val) ≤ 4*δ := by
  obtain ⟨j,hj,hu⟩ := choose_extent ha
  refine ⟨j+1, Nat.succ_pos _, by simpa only [Nat.cast_add, Nat.cast_one, extent] using hj,
    fun i => ?_⟩
  have h : (i.val:ℝ) ≤ j := by exact_mod_cast (show i.val ≤ j by omega)
  unfold extent at *
  push_cast
  linarith only [hu,mul_le_mul_of_nonneg_left h (mesh_pos n).le]

/-- The periodic pair bounds of Lemma 3.1 without periodic heat-kernel
asymptotics. A fixed positive test controls the zero mode. An average
of free Dirichlet columns tests the infrared inequality. -/
theorem pair_lemma {p : Parameters} (spin : PairInequalities) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, PairControl p n s C := by
  obtain ⟨K,hk,hcol⟩ := dir
  obtain ⟨d,P,hpos,hP,hcube⟩ := small
  let δ := min (d/4) (1/80)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 4*δ ≤ d := by linarith only [show δ ≤ d/4 from min_le_left _ _]
  have hsmall : 4*δ ≤ 1/20 := by linarith only [show δ ≤ 1/80 from min_le_right _ _]
  obtain ⟨t,ht⟩ := Bump.zero_mode bump p.mass s
  let H := max t 0
  have hH : 0 ≤ H := le_max_right _ _
  let B := excess K P H δ s
  let D := error K P H δ s
  let A := 2*K + B*Surface.R s
  have hB : 0 ≤ B := by unfold B excess loss size penalty diagLoss; positivity
  let C := max 1 (max D A)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hcol,ht,Cut.mesh_small.eventually (gt_mem_nhds hδ)] with n hn ht' ha
  obtain ⟨m,hm,hmin,hmax⟩ := choose_size ha.le
  have hh : extent n m ≤ 4*δ := hmax ⟨0,hm⟩
  have hg : chi p p.mass n s ≤ H := ht'.trans (le_max_left _ _)
  have htest := finite_comparison spin add dom hk hP hδ hm hmin (by linarith only [hh,hsmall]) hg
    (hcube n m (hh.trans hd)) (fun x i => hn s _ ((hmax i).trans hsmall) x)
  refine ⟨zero_le_one.trans (le_max_left _ _), ?_, fun x y =>
    (htest x y).1.trans ((le_max_left D A).trans (le_max_right 1 _))⟩
  intro x y
  have hb : mesh n ≤ 1 := by linarith only [show mesh n < δ from ha,hsmall,hδ]
  have hn' : 0 ≤ distance x y + mesh n := add_nonneg (Real.sqrt_nonneg _) (mesh_pos _).le
  have he : W K x y * (distance x y + mesh n) ≤ 2*K :=
    (mul_le_mul_of_nonneg_left (distance_rad x y) (div_nonneg hk.le (rad_pos _ _).le)).trans_eq
      (by have := rad_pos x y; field_simp)
  refine (mul_le_mul_of_nonneg_right (htest x y).2 hn').trans ?_
  rw [add_mul]
  refine le_trans (add_le_add he (mul_le_mul_of_nonneg_left (Surface.diameter x y hb) hB)) ?_
  exact (le_max_right D A).trans (le_max_right 1 _)

theorem all_masses {p : Parameters} (spin : PairInequalities) (add : AddBonds)
    (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p) : ReferencePair.Bound p := by
  intro m s
  have bump' : ChartMoments {p with mass := m} := by
    intro t s f h
    exact bump t s f h
  obtain ⟨C,hC,h⟩ := pair_lemma spin add (dom m) (small m) dir bump' s
  exact ⟨C,hC.le,h.mono fun _ h => h.difference⟩

/-- Susceptibility conclusion of Theorem 7.1 given zero-field weak
convergence on the reference volumes and the listed estimates. -/
theorem ray {p : Parameters} (hz : ZhaoEstimates p) (hc : CriticalScales p)
    (spin : SpinInequalities) (pair : PairInequalities) (four : Lebowitz)
    (add : AddBonds) (field : EnlargeMean)
    (dom : ∀ m, GaussianDomination {p with mass := m})
    (small : ∀ m, SmallCubes {p with mass := m}) (dir : DirichletColumns)
    (bump : ChartMoments p) (t : ReferencePair.Converges p) :
    (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
    hotMasses p = Set.Ioi (criticalMass p) ∧
    Tendsto (adjusted p) atTop (𝓝 (criticalMass p)) :=
  ReferencePair.threshold hz hc spin pair four add field
    (all_masses pair add dom small dir bump) t

end Infrared

end QuarticField
end
