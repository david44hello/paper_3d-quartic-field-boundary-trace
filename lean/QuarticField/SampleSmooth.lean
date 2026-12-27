-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FreeLimit
public import QuarticField.LatticeIntegral
public import QuarticField.CriticalGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.Infrared
open SharpEnergy

def position (n s : ℕ) (i : Torus n s) : Space := point n (Critical.coord i)

def sampleWeights (s : ℕ) (f : Test) (n : ℕ) (i : Torus n s) :=
  mesh n ^ 3 * f (position n s i)

def grid (s : ℕ) (K : Set Space) (n : ℕ) := K ∩ Set.range (position n s)

variable {n s : ℕ} {K : Set Space} {f : Test}

/-- The open chart avoids the tie between the two lifts on a periodic face. -/
theorem position_wrap {u : Site} (hu : point n u ∈ chart s) :
    Critical.coord (Critical.wrap n s u) = u := by
  rw [chart, Metric.mem_ball, dist_zero_right] at hu
  have h : (2 : ℝ) * Geometry.radius u < (period n s : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
    rw [Geometry.mesh_period]
    linarith only [hu, Recenter.radius n u]
  exact Critical.unroll (fun _ => rfl) (by exact_mod_cast h)

/-- The nonzero summands all occur among the canonical lifts, exactly once. -/
private theorem chart_sum (hs : K ⊆ chart s) (hf : f ∈ regionTests K) (n : ℕ)
    (a : Site → ℝ) :
    (∑' u : Site, f (point n u) * a u) =
      ∑ i : Torus n s, f (position n s i) * a (Critical.coord i) := by
  let lift : Torus n s → Site := Critical.coord
  have hz (u) (hu : u ∉ Finset.univ.image lift) : f (point n u) * a u = 0 := by
    suffices h : f (point n u) = 0 by rw [h, zero_mul]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hu (Finset.mem_image.mpr
      ⟨Critical.wrap n s u, Finset.mem_univ _, position_wrap (hs (hf h))⟩)
  rw [tsum_eq_sum hz, Finset.sum_image (show Function.Injective lift from
    Critical.coord_injective).injOn]
  rfl

/-- Exact sampling of the periodic field at every mesh. -/
theorem sample_evaluates (_hk : IsCompact K) (hs : K ⊆ chart s) :
    ∀ f ∈ regionTests K, ∀ᶠ n in atTop, ∀ φ,
      torusField n s φ f = smear (sampleWeights s f n) φ := by
  intro f hf
  refine Eventually.of_forall fun n φ => ?_
  change mesh n ^ 3 * (∑' u : Site, f (point n u) * φ (Critical.wrap n s u)) = _
  rw [chart_sum hs hf n (fun u => φ (Critical.wrap n s u)), Finset.mul_sum, smear]
  simp only [sampleWeights, Critical.wrap_coord, mul_assoc]

theorem sample_weak (_hk : IsCompact K) (hs : K ⊆ chart s) :
    ∀ f ∈ regionTests K, ∀ g : C(Space, ℝ),
      Tendsto (fun n => (atoms (position n s) (sampleWeights s f n)).eval g)
        atTop (𝓝 ((testWeight f).eval g)) := by
  intro f hf g
  rw [testWeight_eval f g.continuous]
  refine (lattice_integral_mul f g.continuous).congr' (Eventually.of_forall fun n => ?_)
  simp only [atoms_eval, chart_sum hs hf n (fun u => g (point n u)), Finset.mul_sum,
    sampleWeights, position, mul_assoc]

/-- Count samples about an arbitrary real centre by translating their
lifts by the lattice point immediately below the centre. -/
theorem position_ball_count (n s : ℕ) (x : Space) {r : ℝ} (hr : mesh n ≤ r) :
    mesh n ^ 3 * ((Finset.univ.filter (fun i : Torus n s =>
      position n s i ∈ Metric.ball x r)).card : ℝ) ≤ (5 * r) ^ 3 := by
  let S := Finset.univ.filter fun i : Torus n s => position n s i ∈ Metric.ball x r
  let u := Recenter.offset n x
  let v : Torus n s → Site := fun i => Critical.coord i - u
  let N := ⌊2 * r / mesh n⌋₊
  have ha := mesh_pos n
  have hp := ha.trans_le hr
  have hv : Function.Injective v := fun _ _ h => Critical.coord_injective (sub_left_inj.mp h)
  have hmem (i) (hi : i ∈ S) : v i ∈ Geometry.cube N := by
    have hdist := Metric.mem_ball.mp (Finset.mem_filter.mp hi).2
    rw [Geometry.mem_cube]
    apply Nat.le_floor
    apply (le_div_iff₀' ha).mpr
    refine (Recenter.radius n (v i)).trans ?_
    rw [show v i = Critical.coord i - u from rfl, Recenter.sub, ← dist_eq_norm]
    refine (dist_triangle _ x _).trans ?_
    exact (add_le_add hdist.le ((Recenter.close n x).trans hr)).trans_eq (two_mul r).symm
  have hcard : S.card ≤ (2 * N + 1)^3 :=
    (Finset.card_le_card_of_injOn v hmem hv.injOn).trans_eq (Geometry.cube_card N)
  have hN : mesh n * (N : ℝ) ≤ 2 * r :=
    (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
  have hb : mesh n * (↑(2 * N + 1) : ℝ) ≤ 5 * r := by
    push_cast
    linarith only [hN, hr]
  calc
    _ ≤ mesh n ^ 3 * (↑(2 * N + 1) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (pow_pos ha _).le
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb _

/-- On the scale of the mesh or larger the weighted point count has
quadratic growth. For radii above one use the entire torus volume. -/
private theorem quadratic_count (n s : ℕ) (x : Space) {r : ℝ} (hr : mesh n ≤ r) :
    mesh n ^ 3 * ((Finset.univ.filter (fun i : Torus n s =>
      position n s i ∈ Metric.ball x r)).card : ℝ) ≤
        max 125 ((side s : ℝ) ^ 3) * r ^ 2 := by
  rcases le_total r 1 with h | h
  · refine (position_ball_count n s x hr).trans ?_
    calc
      (5 * r)^3 = (125 * r) * r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 125) h).trans
          (le_max_left _ _)) (sq_nonneg _)
  · have ha := mesh_pos n
    have hcard : ((Finset.univ.filter (fun i : Torus n s =>
        position n s i ∈ Metric.ball x r)).card : ℝ) ≤ Fintype.card (Torus n s) := by
      exact_mod_cast Finset.card_le_univ _
    refine (mul_le_mul_of_nonneg_left hcard (pow_pos ha 3).le).trans ?_
    rw [PeriodicMass.volume_eq]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))

private theorem sample_mass (n s : ℕ) (f : Test) (A : Set Space) :
    (atoms (position n s) (sampleWeights s f n)).total A =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => position n s i ∈ A),
        |sampleWeights s f n i|) := by
  rw [atoms_total, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs]
  by_cases hi : position n s i ∈ A <;> simp [hi]

/-- Both signs of the sampled measure are carried by the grid. The
constant for the ball estimate may depend on the fixed side and test. -/
theorem sample_control (_hk : IsCompact K) (_hs : K ⊆ chart s) :
    ∀ f ∈ regionTests K, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      Controlled (atoms (position n s) (sampleWeights s f n)) (grid s K n) A (mesh n) := by
  intro f hf
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  refine ⟨max 125 ((side s : ℝ) ^ 3) * M, by positivity, Eventually.of_forall fun n => ?_⟩
  constructor
  · rw [ae_iff, atoms_total, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : position n s i ∈ grid s K n
    · simp [smul_apply, Measure.dirac_apply, hi]
    have hz : f (position n s i) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hi ⟨hf h, mem_range_self i⟩
    simp [sampleWeights, hz]
  · intro x r hr _
    rw [sample_mass]
    apply ENNReal.ofReal_le_ofReal
    let S := Finset.univ.filter fun i : Torus n s => position n s i ∈ Metric.ball x r
    have bound (i) (_ : i ∈ S) : |sampleWeights s f n i| ≤ mesh n ^ 3 * M := by
      have hpos := pow_pos (mesh_pos n) 3
      rw [sampleWeights, abs_mul, abs_of_pos hpos, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) hpos.le
    refine (Finset.sum_le_card_nsmul S _ _ bound).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ = (mesh n ^ 3 * (S.card : ℝ)) * M := by ring
      _ ≤ (max 125 ((side s : ℝ) ^ 3) * r ^ 2) * M :=
        mul_le_mul_of_nonneg_right (quadratic_count n s x hr) hM0
      _ = _ := by ring

end QuarticField.Infrared
end
