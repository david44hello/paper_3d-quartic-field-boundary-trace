-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SharpEnergy
public import QuarticField.Euclidean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.AreaSplit
open SharpEnergy
open Surface (euclideanDist euclidean_continuous euclidean_compare euclidean_triangle)

/-! The measure is Euclidean surface area and sharing uses closed Euclidean balls.
The transport estimates use the maximum norm on `Space`, as in `Growth`.
Sites may coincide and the active set need not exhaust the index type. -/

variable {S : Set Space} {A C a : ℝ}

theorem ae_surface (hS : IsCompact S) : ∀ᵐ x ∂surfaceMeasure S, x ∈ S :=
  ae_restrict_mem hS.measurableSet

theorem finite_surface (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0) :
    IsFiniteMeasure (surfaceMeasure S) := by
  obtain ⟨M, hM⟩ := Growth.mass hS.isBounded A
  exact ⟨(hM _ 0 zero_le_one area (ae_surface hS)).trans_lt (by finiteness)⟩

section Finite
variable {I : Type*} [Fintype I] (z : I → Space) (active : Set I) (a : ℝ)

/-- A site contributes at the surface point x exactly on this set. -/
def patch (i : I) : Set Space := {x | i ∈ active ∧ euclideanDist (z i) x ≤ 4 * a}

omit [Fintype I] in
theorem measurable_patch (i : I) : MeasurableSet (patch z active a i) := by
  by_cases hi : i ∈ active
  · simpa [patch, hi] using
      (measurableSet_le (euclidean_continuous (z i)).measurable measurable_const :
        MeasurableSet {x : Space | euclideanDist (z i) x ≤ 4 * a})
  · simp [patch, hi]

/-- Real-valued multiplicity for use in the mass formula. -/
def count (x : Space) : ℝ :=
  ∑ i, (patch z active a i).indicator (fun _ => (1 : ℝ)) x

theorem count_eq_card (x : Space) :
    count z active a x =
      ((Finset.univ.filter fun i => i ∈ active ∧ euclideanDist (z i) x ≤ 4 * a).card : ℝ) := by
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ active ∧ euclideanDist (z i) x ≤ 4 * a <;> simp [Set.indicator, patch, hi]

def share (i : I) (x : Space) : ℝ :=
  (patch z active a i).indicator (fun _ => (1 : ℝ)) x / count z active a x

def mass (S : Set Space) (i : I) : ℝ := ∫ x, share z active a i x ∂surfaceMeasure S

theorem measurable_share (i : I) : Measurable (share z active a i) := by
  have hm (j : I) : Measurable ((patch z active a j).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (measurable_patch z active a j)
  exact (hm i).div (Finset.measurable_sum _ fun j _ => hm j)

theorem share_nonneg (i : I) (x : Space) : 0 ≤ share z active a i x := by
  rw [share, count_eq_card]
  exact div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)

theorem mass_nonneg (S : Set Space) (i : I) : 0 ≤ mass z active a S i :=
  integral_nonneg (share_nonneg z active a i)

theorem mass_inactive {i : I} (hi : i ∉ active) : mass z active a S i = 0 := by
  simp [mass, share, patch, hi]

theorem sum_share {x : Space} (hx : 1 ≤ count z active a x) :
    ∑ i, share z active a i x = 1 := by
  unfold share
  rw [← Finset.sum_div]
  exact div_self (zero_lt_one.trans_le hx).ne'

theorem share_le_one {x : Space} (hx : 1 ≤ count z active a x) (i : I) :
    share z active a i x ≤ 1 :=
  (Finset.single_le_sum (f := fun j => share z active a j x)
    (fun j _ => share_nonneg z active a j x) (Finset.mem_univ i)).trans_eq
      (sum_share z active a hx)

variable {z active a}

omit [Fintype I] in
theorem patch_dist {i : I} {x : Space} (hit : x ∈ patch z active a i) :
    dist (z i) x ≤ 4 * a :=
  (euclidean_compare _ _).1.trans hit.2

theorem integrable_share (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x) (i : I) :
    Integrable (share z active a i) (surfaceMeasure S) := by
  have := finite_surface hS area
  refine (integrable_const (1 : ℝ)).mono' (measurable_share z active a i).aestronglyMeasurable ?_
  filter_upwards [ae_surface hS] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg _ _ _ _ _)]
  exact share_le_one z active a (cover x hx) i

/-- Pairing with arbitrary site data can be computed on the original surface. -/
theorem transport (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x) (v : I → ℝ) :
    ∑ i, mass z active a S i * v i =
      ∫ x, ∑ i, share z active a i x * v i ∂surfaceMeasure S := by
  rw [integral_finsetSum _ (fun i _ => (integrable_share hS area cover i).mul_const (v i))]
  simp only [mass, integral_mul_const]

theorem sum_mass (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x) :
    ∑ i, mass z active a S i = (surfaceMeasure S).real univ := by
  have ht := transport hS area cover (fun _ => 1)
  simp only [mul_one] at ht
  rw [ht]
  calc
    _ = ∫ _ : Space, (1 : ℝ) ∂surfaceMeasure S :=
      integral_congr_ae ((ae_surface hS).mono fun x hx => sum_share z active a (cover x hx))
    _ = _ := by simp [integral_const]

theorem average_le {x : Space} (hx : 1 ≤ count z active a x) {v : I → ℝ} {B : ℝ}
    (hv : ∀ i, x ∈ patch z active a i → v i ≤ B) :
    ∑ i, share z active a i x * v i ≤ B := by
  calc
    _ ≤ ∑ i, share z active a i x * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : x ∈ patch z active a i
      · exact mul_le_mul_of_nonneg_left (hv i hi) (share_nonneg _ _ _ _ _)
      · simp [share, hi]
    _ = B := by rw [← Finset.sum_mul, sum_share z active a hx, one_mul]

theorem abs_average_le {x : Space} (hx : 1 ≤ count z active a x) {v : I → ℝ} {B : ℝ}
    (hv : ∀ i, x ∈ patch z active a i → |v i| ≤ B) :
    |∑ i, share z active a i x * v i| ≤ B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_of_nonneg (share_nonneg z active a _ x)]
  exact average_le hx hv

theorem area_real_le (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (x : Space) {r : ℝ} (hr : 0 < r) :
    (surfaceMeasure S).real (Metric.ball x r) ≤ A * r ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (area x r hr.le hr)

/-- An individual mass is bounded above even without projection data. -/
theorem mass_upper (hS : IsCompact S) (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (ha : 0 < a) (cover : ∀ x ∈ S, 1 ≤ count z active a x) (i : I) :
    mass z active a S i ≤ 25 * A * a ^ 2 := by
  have := finite_surface hS area
  calc
    _ ≤ ∫ x, (Metric.ball (z i) (5 * a)).indicator (fun _ => (1 : ℝ)) x ∂surfaceMeasure S := by
      refine integral_mono_ae (integrable_share hS area cover i)
        ((integrable_const _).indicator measurableSet_ball) ?_
      filter_upwards [ae_surface hS] with x hx
      by_cases hi : x ∈ patch z active a i
      · have hb : x ∈ Metric.ball (z i) (5 * a) := by
          rw [Metric.mem_ball, dist_comm]
          linarith [patch_dist hi]
        rw [Set.indicator_of_mem hb]
        exact share_le_one z active a (cover x hx) i
      · rw [share, Set.indicator_of_notMem hi, zero_div]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ = (surfaceMeasure S).real (Metric.ball (z i) (5 * a)) := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
    _ ≤ A * (5 * a) ^ 2 := area_real_le hA area _ (by positivity)
    _ = _ := by ring

/-- The maximum-norm ball of radius a around the witness fits inside the
sharing patch, even at Euclidean distance exactly 2a from the site. -/
theorem mass_lower (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (_ha : 0 < a) (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    (overlap : ∀ x ∈ S, count z active a x ≤ C)
    {i : I} (hi : i ∈ active) {p : Space} (hp : p ∈ S) (near : euclideanDist (z i) p ≤ 2 * a)
    {c : ℝ} (lower : c * a ^ 2 ≤ (surfaceMeasure S).real (Metric.ball p a)) :
    c / C * a ^ 2 ≤ mass z active a S i := by
  have := finite_surface hS area
  have hC : 0 < C := zero_lt_one.trans_le ((cover p hp).trans (overlap p hp))
  calc
    _ = c * a ^ 2 * (1 / C) := by ring
    _ ≤ (surfaceMeasure S).real (Metric.ball p a) * (1 / C) :=
      mul_le_mul_of_nonneg_right lower (by positivity)
    _ = ∫ x, (Metric.ball p a).indicator (fun _ => 1 / C) x ∂surfaceMeasure S := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    _ ≤ _ := by
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_ball)
        (integrable_share hS area cover i) ?_
      filter_upwards [ae_surface hS] with x hx
      by_cases hb : x ∈ Metric.ball p a
      · have hit : x ∈ patch z active a i := by
          rw [Metric.mem_ball, dist_comm] at hb
          refine ⟨hi, (euclidean_triangle (z i) p x).trans ?_⟩
          linarith only [near, hb, (euclidean_compare p x).2]
        rw [Set.indicator_of_mem hb, share, Set.indicator_of_mem hit]
        exact one_div_le_one_div_of_le (zero_lt_one.trans_le (cover x hx)) (overlap x hx)
      · rw [Set.indicator_of_notMem hb]
        exact share_nonneg _ _ _ _ _

/-- Absolute atomic mass, including coincident sites, as a surface integral. -/
theorem atoms_total_eq (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    (y : I → Space) (v : I → ℝ) (E : Set Space) :
    (atoms y (fun i => mass z active a S i * v i)).total E =
      ENNReal.ofReal (∫ x, ∑ i, share z active a i x *
        (if y i ∈ E then |v i| else 0) ∂surfaceMeasure S) := by
  rw [← transport hS area cover (fun i => if y i ∈ E then |v i| else 0),
    atoms_total, sum_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
      abs_mul, abs_of_nonneg (mass_nonneg _ _ _ _ _)]
    by_cases hi : y i ∈ E <;> simp [hi]
  · intro i _
    exact mul_nonneg (mass_nonneg _ _ _ _ _) (by split <;> positivity)

/-- Any relocation within k mesh widths of every contributing surface point
preserves quadratic growth above the mesh, for arbitrary bounded signed data. -/
theorem growth_of_transport (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    {y : I → Space} {k B : ℝ} (hk : 0 ≤ k)
    (move : ∀ i x, x ∈ patch z active a i → dist (y i) x ≤ k * a)
    {v : I → ℝ} (hB : 0 ≤ B) (bound : ∀ i ∈ active, |v i| ≤ B) :
    Growth (atoms y (fun i => mass z active a S i * v i)).total
      (B * A * (k + 1) ^ 2) a := by
  have := finite_surface hS area
  intro p r har hr
  rw [atoms_total_eq hS area cover]
  apply ENNReal.ofReal_le_ofReal
  let R := (k + 1) * r
  have hR : 0 < R := by unfold R; positivity
  let v' (i : I) := if y i ∈ Metric.ball p r then |v i| else 0
  calc
    _ ≤ ∫ x, (Metric.ball p R).indicator (fun _ => B) x ∂surfaceMeasure S := by
      have hi (i : I) (_ : i ∈ Finset.univ) :=
        (integrable_share hS area cover i).mul_const (v' i)
      refine integral_mono_ae (integrable_finsetSum _ hi)
        ((integrable_const _).indicator measurableSet_ball) ?_
      filter_upwards [ae_surface hS] with x hx
      apply average_le (cover x hx)
      intro i hit
      split
      · rename_i h
        have hb : x ∈ Metric.ball p R := by
          rw [Metric.mem_ball] at h ⊢
          refine (dist_triangle x (y i) p).trans_lt ?_
          rw [dist_comm x, show R = k * r + r by unfold R; ring]
          exact add_lt_add_of_le_of_lt
            ((move i x hit).trans (mul_le_mul_of_nonneg_left har hk)) h
        rw [Set.indicator_of_mem hb]
        exact bound i hit.1
      · exact Set.indicator_nonneg (fun _ _ => hB) _
    _ = (surfaceMeasure S).real (Metric.ball p R) * B := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    _ ≤ A * R ^ 2 * B := mul_le_mul_of_nonneg_right (area_real_le hA area p hR) hB
    _ = _ := by unfold R; ring

theorem growth (hS : IsCompact S) (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    {v : I → ℝ} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ i ∈ active, |v i| ≤ B) :
    Growth (atoms z (fun i => mass z active a S i * v i)).total (25 * B * A) a := by
  convert growth_of_transport hS hA area cover (y := z) (k := 4) (by norm_num)
    (fun _ _ hx => patch_dist hx) hB bound using 1
  ring

omit [Fintype I] in
theorem projected_dist {p : I → Space}
    (near : ∀ i ∈ active, dist (z i) (p i) ≤ 2 * a) (i : I) (x : Space)
    (hit : x ∈ patch z active a i) : dist (p i) x ≤ 6 * a := by
  refine (dist_triangle (p i) (z i) x).trans ?_
  rw [dist_comm (p i)]
  linarith [near i hit.1, patch_dist hit]

theorem projected_growth (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    {p : I → Space} (near : ∀ i ∈ active, dist (z i) (p i) ≤ 2 * a)
    {v : I → ℝ} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ i ∈ active, |v i| ≤ B) :
    Growth (atoms p (fun i => mass z active a S i * v i)).total (49 * B * A) a := by
  convert growth_of_transport hS hA area cover (k := 6) (by norm_num)
    (projected_dist near) hB bound using 1
  ring

theorem carrier {y : I → Space} {E : Set Space} (hy : ∀ i ∈ active, y i ∈ E)
    (v : I → ℝ) :
    ∀ᵐ x ∂(atoms y (fun i => mass z active a S i * v i)).total, x ∈ E := by
  rw [ae_iff, atoms_total, sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ active
  · simp [smul_apply, Measure.dirac_apply, hy i hi]
  · simp [mass_inactive z active a hi]

theorem mass_growth (hS : IsCompact S) (hA : 0 ≤ A) (area : Growth (surfaceMeasure S) A 0)
    (cover : ∀ x ∈ S, 1 ≤ count z active a x) :
    Growth (atoms z (mass z active a S)).total (25 * A) a := by
  simpa only [mul_one] using growth hS hA area cover (v := fun _ => 1) zero_le_one
    (fun _ _ => by simp)

theorem projected_mass_growth (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (cover : ∀ x ∈ S, 1 ≤ count z active a x)
    {p : I → Space} (near : ∀ i ∈ active, dist (z i) (p i) ≤ 2 * a) :
    Growth (atoms p (mass z active a S)).total (49 * A) a := by
  simpa only [mul_one] using projected_growth hS hA area cover near
    (v := fun _ => 1) zero_le_one (fun _ _ => by simp)

end Finite

section Limit
variable {N : Type*} {l : Filter N} [l.IsCountablyGenerated]
  {I : N → Type*} [∀ n, Fintype (I n)]
  {z p y : ∀ n, I n → Space} {active : ∀ n, Set (I n)} {a : N → ℝ}

/-- Transport bounded data continuous at almost every image point. The target
can include both the projection and the site. No measurability of the chosen
projections is needed, since the sums are finite at each mesh. -/
theorem weak_transport (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    {X : Type*} [MetricSpace X] {D : Set X} {u : Space → X} {v : ∀ n, I n → X}
    (move : ∀ᶠ n in l, ∀ i x, x ∈ S → x ∈ patch (z n) (active n) (a n) i →
      v n i ∈ D ∧ dist (v n i) (u x) ≤ 6 * a n)
    {f : X → ℝ} {M : ℝ} (bound : ∀ t ∈ D, |f t| ≤ M)
    (cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt f D (u x)) :
    Tendsto (fun n => ∑ i, mass (z n) (active n) (a n) S i * f (v n i))
      l (𝓝 (∫ x, f (u x) ∂surfaceMeasure S)) := by
  have := finite_surface hS area
  let F (n : N) (x : Space) :=
    ∑ i, share (z n) (active n) (a n) i x * f (v n i)
  have lim : Tendsto (fun n => 6 * a n) l (𝓝 0) := by
    simpa using ha.const_mul 6
  have hF : Tendsto (fun n => ∫ x, F n x ∂surfaceMeasure S) l
      (𝓝 (∫ x, f (u x) ∂surfaceMeasure S)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [cover] with n hn
      exact (integrable_finsetSum Finset.univ (fun i _ =>
        (integrable_share hS area hn i).mul_const (f (v n i)))).aestronglyMeasurable
    · filter_upwards [cover, move] with n hn hm
      filter_upwards [ae_surface hS] with x hx
      rw [Real.norm_eq_abs]
      exact abs_average_le (hn x hx) fun i hi => bound _ (hm i x hx hi).1
    · filter_upwards [ae_surface hS, cont] with x hx hc
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (half_pos hε)
      filter_upwards [cover, move, lim.eventually (gt_mem_nhds hδ)] with n hn hm hs
      rw [Real.dist_eq]
      have he : F n x - f (u x) = ∑ i, share (z n) (active n) (a n) i x *
          (f (v n i) - f (u x)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_share _ _ _ (hn x hx), one_mul, F]
      rw [he]
      refine lt_of_le_of_lt (abs_average_le (hn x hx) ?_) (half_lt_self hε)
      intro i hi
      obtain ⟨hD, hdist⟩ := hm i x hx hi
      simpa only [Real.dist_eq] using (hd hD (hdist.trans_lt hs)).le
  refine hF.congr' ?_
  filter_upwards [cover] with n hn
  exact (transport hS area hn (fun i => f (v n i))).symm

/-- Weak convergence of the unprojected surface masses for every continuous
ambient test, using only coverage and the upper area estimate. -/
theorem weak (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (g : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (z n) (mass (z n) (active n) (a n) S)).eval g)
      l (𝓝 (∫ x, g x ∂surfaceMeasure S)) := by
  obtain ⟨M, hM⟩ := (hS.cthickening (r := 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  simp only [atoms_eval]
  refine weak_transport hS area ha cover (u := id) (v := z) (D := Metric.cthickening 1 S)
    (f := g) (M := M) ?_ (fun t ht => by simpa using hM t ht)
    (ae_of_all _ fun x => g.continuous.continuousWithinAt)
  filter_upwards [ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn
  intro i x hx hit
  have hd : dist (z n i) x ≤ 6 * a n := by
    linarith [patch_dist hit, dist_nonneg (x := z n i) (y := x)]
  exact ⟨Metric.mem_cthickening_of_dist_le _ x _ S hx (by linarith), hd⟩

/-- The smear is evaluated on the surface, while the ambient test may be
evaluated either at the original site or after projection. -/
theorem weak_smear_of_move (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n)
    (move : ∀ᶠ n in l, ∀ i x, x ∈ patch (z n) (active n) (a n) i →
      dist (y n i) x ≤ 6 * a n)
    {b : Space → ℝ} {B : ℝ} (bound : ∀ t ∈ S, |b t| ≤ B)
    (cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) (g : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (y n)
      (fun i => mass (z n) (active n) (a n) S i * b (p n i))).eval g)
      l (𝓝 (∫ x, b x * g x ∂surfaceMeasure S)) := by
  let D := S ×ˢ Metric.cthickening 1 S
  obtain ⟨M, hM⟩ := (hS.cthickening (r := 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  simp only [atoms_eval, mul_assoc]
  refine weak_transport hS area ha cover (u := fun x => (x, x))
    (v := fun n i => (p n i, y n i)) (D := D)
    (f := fun t => b t.1 * g t.2) (M := B * M) ?_ ?_ ?_
  · filter_upwards [proj, move, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))]
      with n hn hm hs
    intro i x hx hit
    have hy := hm i x hit
    refine ⟨⟨(hn i hit.1).1, Metric.mem_cthickening_of_dist_le _ x _ S hx (by linarith)⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_le (projected_dist (fun j hj => (hn j hj).2) i x hit) hy
  · intro t ht
    rw [abs_mul]
    have hg : |g t.2| ≤ M := by simpa using hM t.2 ht.2
    exact mul_le_mul (bound t.1 ht.1) hg (abs_nonneg _) ((abs_nonneg _).trans (bound t.1 ht.1))
  · filter_upwards [cont] with x hx
    have hfst : ContinuousWithinAt Prod.fst D (x, x) := continuous_fst.continuousWithinAt
    have hb : ContinuousWithinAt (fun t : Space × Space => b t.1) D (x, x) :=
      ContinuousWithinAt.comp (f := Prod.fst) (g := b) hx hfst (fun _ ht => ht.1)
    exact hb.mul (g.continuous.comp continuous_snd).continuousWithinAt

/-- Signed surface smears on the lattice. Continuity is needed only relative
to S and outside a set of zero area. -/
theorem weak_smear (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n)
    {b : Space → ℝ} {B : ℝ} (bound : ∀ t ∈ S, |b t| ≤ B)
    (cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) (g : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (z n)
      (fun i => mass (z n) (active n) (a n) S i * b (p n i))).eval g)
      l (𝓝 (∫ x, b x * g x ∂surfaceMeasure S)) := by
  refine weak_smear_of_move hS area ha cover proj ?_ bound cont g
  exact Eventually.of_forall fun n i x hit => by
    linarith [patch_dist hit, dist_nonneg (x := z n i) (y := x)]

theorem weak_projected_smear (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n)
    {b : Space → ℝ} {B : ℝ} (bound : ∀ t ∈ S, |b t| ≤ B)
    (cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) (g : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (p n)
      (fun i => mass (z n) (active n) (a n) S i * b (p n i))).eval g)
      l (𝓝 (∫ x, b x * g x ∂surfaceMeasure S)) := by
  refine weak_smear_of_move hS area ha cover proj ?_ bound cont g
  filter_upwards [proj] with n hn
  exact projected_dist (fun i hi => (hn i hi).2)

theorem weak_projected (hS : IsCompact S) (area : Growth (surfaceMeasure S) A 0)
    (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n)
    (g : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (p n) (mass (z n) (active n) (a n) S)).eval g)
      l (𝓝 (∫ x, g x ∂surfaceMeasure S)) := by
  simpa only [mul_one, one_mul] using weak_projected_smear hS area ha cover proj
    (b := fun _ => 1) (B := 1) (fun _ _ => by simp)
    (ae_of_all _ fun _ => continuousWithinAt_const) g

/-- The three surface conclusions in `SharpEnergy.Smoothing` with a common
growth constant. For a test function the limiting density is definitionally
`surfaceWeight`. Measurability here is used to evaluate that density. -/
theorem surface_data (hS : IsCompact S) (hA : 0 ≤ A)
    (area : Growth (surfaceMeasure S) A 0) (ha : Tendsto a l (𝓝 0))
    (cover : ∀ᶠ n in l, ∀ x ∈ S, 1 ≤ count (z n) (active n) (a n) x)
    (proj : ∀ᶠ n in l, ∀ i ∈ active n, p n i ∈ S ∧ dist (z n i) (p n i) ≤ 2 * a n)
    {K : Set Space} (inside : S ⊆ K) {D : N → Set Space}
    (sites : ∀ᶠ n in l, ∀ i ∈ active n, z n i ∈ D n)
    {b : Space → ℝ} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ t ∈ S, |b t| ≤ B)
    (hm : Measurable b) (cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) :
    ∃ hb : Integrable b (surfaceMeasure S),
      (∀ᶠ n in l, Controlled (atoms (z n)
        (fun i => mass (z n) (active n) (a n) S i * b (p n i))) (D n) (25 * B * A) (a n)) ∧
      Controlled (density (surfaceMeasure S) b hb) K (25 * B * A) 0 ∧
      ∀ g : C(Space, ℝ), Tendsto (fun n => (atoms (z n)
        (fun i => mass (z n) (active n) (a n) S i * b (p n i))).eval g)
        l (𝓝 ((density (surfaceMeasure S) b hb).eval g)) := by
  have := finite_surface hS area
  have hb : Integrable b (surfaceMeasure S) := by
    refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_surface hS] with x hx
    simpa only [Real.norm_eq_abs] using bound x hx
  refine ⟨hb, ?_, ?_, ?_⟩
  · filter_upwards [cover, proj, sites] with n hn hp hd
    exact ⟨carrier hd _, growth hS hA area hn hB (fun i hi => bound _ (hp i hi).1)⟩
  · refine density_controlled hb hm ((ae_surface hS).mono fun _ hx _ => inside hx)
      fun x r hr hr' => ?_
    calc
      _ ≤ ∫⁻ _ in Metric.ball x r, ENNReal.ofReal B ∂surfaceMeasure S := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_surface hS)] with t ht
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (bound t ht)
      _ = ENNReal.ofReal B * surfaceMeasure S (Metric.ball x r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (A * r ^ 2) :=
        mul_le_mul_right (area x r hr hr') _
      _ ≤ ENNReal.ofReal (25 * B * A * r ^ 2) := by
        rw [← ENNReal.ofReal_mul hB]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB (by norm_num)) hA) (sq_nonneg _)
  · intro g
    have hg := integrable_on_carrier hS (ae_surface hS) g.continuous.continuousOn
    have hi : Integrable (fun x => b x * g x) (surfaceMeasure S) := by
      refine (hg.norm.const_mul B).mono' (hm.mul g.continuous.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_surface hS] with x hx
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (bound x hx) (abs_nonneg _)
    rw [density_eval hb hm g.continuous.aestronglyMeasurable hi]
    exact weak_smear hS area ha cover proj bound cont g

end Limit

end QuarticField.AreaSplit
end
