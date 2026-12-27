-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.KernelSampling
public import QuarticField.JointLattice
public import QuarticField.SurfaceGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.Infrared
open SharpEnergy

variable {n s : ℕ} {K U S : Set Space} {f : Test} {g : ℕ → Test}

private def sampleCell (n s : ℕ) (i : Torus n s) : Set Space :=
  Set.univ.pi fun k => Ico (position n s i k) (position n s i k + mesh n)

private theorem mem_sampleCell (n s : ℕ) (i : Torus n s) (y : Space) :
    y ∈ sampleCell n s i ↔ Recenter.offset n y = Critical.coord i := by
  simp only [sampleCell, position, Set.mem_pi, mem_univ, forall_const, mem_Ico, funext_iff,
    Recenter.offset, Int.floor_eq_iff, le_div_iff₀' (mesh_pos n), div_lt_iff₀' (mesh_pos n),
    point, mul_add, mul_one]

private theorem sampleCell_volume (n s : ℕ) (i : Torus n s) :
    volume (sampleCell n s i) = ENNReal.ofReal (mesh n) ^ 3 := by
  rw [sampleCell, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private theorem sampleCell_measurable (n s : ℕ) (i : Torus n s) :
    MeasurableSet (sampleCell n s i) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

private theorem sampleCell_close {i : Torus n s} {y : Space} (hy : y ∈ sampleCell n s i) :
    dist y (position n s i) ≤ mesh n := by
  rw [position, ← (mem_sampleCell n s i y).mp hy]
  exact Recenter.close n y

/-- The absolute sample minus a uniform error is bounded by the mass of
its cell. The mesh threshold here may depend on the particular test. -/
private theorem sampleCell_bound (s : ℕ) (f : Test) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i : Torus n s,
      |sampleWeights s f n i| - mesh n ^ 3 * δ ≤ ∫ y in sampleCell n s i, |f y| := by
  have hu := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨η,hη,hm⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  filter_upwards [Cut.mesh_small.eventually (gt_mem_nhds hη)] with n hn
  intro i
  have hi : IntegrableOn (fun _ => |f (position n s i)| - δ) (sampleCell n s i) volume :=
    integrableOn_const (by rw [sampleCell_volume]; finiteness)
  have hb : (∫ _ in sampleCell n s i, |f (position n s i)| - δ) ≤
      ∫ y in sampleCell n s i, |f y| := by
    refine setIntegral_mono_on hi (test_integrable f).abs.integrableOn
      (sampleCell_measurable n s i) fun y hy => ?_
    have h := hm ((sampleCell_close hy).trans_lt hn)
    rw [Real.dist_eq, abs_sub_comm] at h
    change |f (position n s i)| - δ ≤ |f y|
    linarith only [h, abs_sub_abs_le_abs_sub (f (position n s i)) (f y)]
  rw [setIntegral_const, smul_eq_mul, Measure.real, sampleCell_volume, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mesh_pos n).le, mul_sub] at hb
  rwa [sampleWeights, abs_mul, abs_of_pos (pow_pos (mesh_pos n) 3)]

/-- Cells with lower corner in the ball are disjoint and lie in the
ball of doubled radius. -/
private theorem sum_cells_le (n s : ℕ) (f : Test) (x : Space) {r : ℝ} (hr : mesh n ≤ r)
    (t : Finset (Torus n s)) (ht : ∀ i ∈ t, position n s i ∈ Metric.ball x r) :
    (∑ i ∈ t, ∫ y in sampleCell n s i, |f y|) ≤ ∫ y in Metric.ball x (2*r), |f y| := by
  have hsub : (⋃ i ∈ t, sampleCell n s i) ⊆ Metric.ball x (2*r) := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    rw [Metric.mem_ball, two_mul]
    exact (dist_triangle _ (position n s i) _).trans_lt
      (add_lt_add_of_le_of_lt ((sampleCell_close hy).trans hr) (Metric.mem_ball.mp (ht i hi)))
  rw [← integral_biUnion_finset t (fun i _ => sampleCell_measurable n s i) ?_
    (fun _ _ => (test_integrable f).abs.integrableOn)]
  · exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (ae_of_all _ fun _ => abs_nonneg _) (test_integrable f).abs.integrableOn
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun y hi hj => hij (Critical.coord_injective ?_)
    exact ((mem_sampleCell n s i y).mp hi).symm.trans ((mem_sampleCell n s j y).mp hj)

private theorem sample_count (n s : ℕ) (x : Space) {r : ℝ} (hr : mesh n ≤ r) :
    mesh n ^ 3 * ((Finset.univ.filter (fun i : Torus n s =>
      position n s i ∈ Metric.ball x r)).card : ℝ) ≤
        max 125 ((side s : ℝ) ^ 3) * r ^ 2 := by
  rcases le_total r 1 with h | h
  · refine (position_ball_count n s x hr).trans ?_
    rw [show (5*r)^3 = (125*r)*r^2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 125) h).trans
        (le_max_left _ _)) (sq_nonneg _)
  · have hcard : ((Finset.univ.filter (fun i : Torus n s =>
        position n s i ∈ Metric.ball x r)).card : ℝ) ≤ Fintype.card (Torus n s) := by
      exact_mod_cast Finset.card_le_univ _
    refine (mul_le_mul_of_nonneg_left hcard (pow_pos (mesh_pos n) 3).le).trans ?_
    rw [PeriodicMass.volume_eq]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))

/-- Cell comparison with arbitrarily small quadratic error, simultaneously
for all centres and all radii at least the mesh. -/
theorem sample_ball_compare (s : ℕ) (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Space, ∀ r : ℝ, mesh n ≤ r →
      (∑ i ∈ Finset.univ.filter (fun i => position n s i ∈ Metric.ball x r),
        |sampleWeights s f n i|) ≤ (∫ y in Metric.ball x (2*r), |f y|) + ε * r^2 := by
  let B := max 125 ((side s : ℝ) ^ 3)
  have hB : 0 < B := lt_max_of_lt_left (by norm_num)
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  filter_upwards [sampleCell_bound s f hδ] with n hn
  intro x r hr
  let t := Finset.univ.filter (fun i => position n s i ∈ Metric.ball x r)
  have hu := (Finset.sum_le_sum (s := t) (fun i _ => hn i)).trans
    (sum_cells_le n s f x hr t (fun _ hi => (Finset.mem_filter.mp hi).2))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hu
  refine (sub_le_iff_le_add.mp hu).trans (add_le_add le_rfl ?_)
  calc
    _ = δ * (mesh n ^ 3 * (t.card : ℝ)) := by ring
    _ ≤ δ * (B * r^2) := mul_le_mul_of_nonneg_left (sample_count n s x hr) hδ.le
    _ = ε * r^2 := by rw [← mul_assoc, div_mul_cancel₀ ε hB.ne']

/-- The sampled absolute masses have a coefficient independent of the
test and of the side whenever the continuum bound has that uniformity. -/
theorem sample_growth (s : ℕ) (f : Test) {C ε : ℝ}
    (h : ∀ x : Space, ∀ r : ℝ, 0 < r → (∫ y in Metric.ball x r, |f y|) ≤ C * r^2)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, Growth (atoms (position n s) (sampleWeights s f n)).total
      (4*C + ε) (mesh n) := by
  filter_upwards [sample_ball_compare s f hε] with n hn
  intro x r hr hp
  have he : (atoms (position n s) (sampleWeights s f n)).total (Metric.ball x r) =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => position n s i ∈ Metric.ball x r),
        |sampleWeights s f n i|) := by
    rw [atoms_total, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs]
    by_cases hi : position n s i ∈ Metric.ball x r <;> simp [hi]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  refine (hn x r hr).trans ((add_le_add (h x (2*r) (by positivity)) le_rfl).trans_eq ?_)
  ring

/-- Uniform control of the continuum and sampled smoothings, in the
order of limits used for the trace. Only the carrier of the fixed-test
estimate is used, so its test-dependent coefficient drops out. -/
theorem approximates_sampled (hk : IsCompact K) (hs : K ⊆ chart s)
    (h : Approximates U S f g) (hf : tsupport f ∩ S ⊆ interior K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ e in atTop, g e ∈ regionTests K ∧
      Controlled (testWeight (g e)) K A 0 ∧
      ∀ᶠ n in atTop, Controlled (atoms (position n s) (sampleWeights s (g e) n))
        (grid s K n) A (mesh n) := by
  obtain ⟨C,hC,inside,grow⟩ := approximates_controlled h hf
  refine ⟨4*C + 1, by positivity, ?_⟩
  filter_upwards [inside] with e he
  have ht := testWeight_controlled he (grow e)
  refine ⟨he, ⟨ht.carrier, ht.growth.mono (by linarith) le_rfl⟩, ?_⟩
  obtain ⟨_,_,hc⟩ := sample_control hk hs (g e) he
  filter_upwards [hc, sample_growth s (g e) (grow e) zero_lt_one] with n hn hb
  exact ⟨hn.carrier, hb⟩

private theorem enlarge_control {v : Weight Space} {A B a : ℝ}
    (hv : Controlled v K A a) (hle : A ≤ B) : Controlled v K B a :=
  ⟨hv.carrier, hv.growth.mono hle le_rfl⟩

/-- The two-scale geometry requires no kernel estimate. The second
layer may be any controlled array converging to the given surface weight. -/
theorem smoothing_of_approximates (hk : IsCompact K) (hs : K ⊆ chart s)
    (h : Approximates U S f g) (hf : tsupport f ∩ S ⊆ interior K)
    {a : ∀ n, Torus n s → ℝ} {v : Weight Space} {B D : ℝ}
    (layer : ∀ᶠ n in atTop, Controlled (atoms (position n s) (a n)) (grid s K n) B (mesh n))
    (limit : Controlled v K D 0)
    (value : ∀ ψ : C(Space, ℝ), v.eval ψ = ∫ y, ψ y * f y ∂surfaceMeasure S)
    (weak : ∀ ψ : C(Space, ℝ), Tendsto (fun n => (atoms (position n s) (a n)).eval ψ)
      atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure S))) :
    (∀ᶠ e in atTop, g e ∈ regionTests K) ∧
    ∃ A : ℝ, 0 ≤ A ∧ Smoothing atTop atTop K (grid s K) mesh A
      (fun n => atoms (position n s) (a n)) v
      (fun e n => atoms (position n s) (sampleWeights s (g e) n))
      (fun e => testWeight (g e)) := by
  obtain ⟨C,hC,hg⟩ := approximates_sampled hk hs h hf
  let A := max C (max B D)
  have hCA : C ≤ A := le_max_left _ _
  have hBA : B ≤ A := le_max_of_le_right (le_max_left _ _)
  have hDA : D ≤ A := le_max_of_le_right (le_max_right _ _)
  refine ⟨hg.mono fun _ he => he.1, A, hC.trans hCA,
    layer.mono fun _ hn => enlarge_control hn hBA, enlarge_control limit hDA,
    ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hg] with e he
    exact he.2.2.mono fun _ hn => enlarge_control hn hCA
  · exact hg.mono fun _ he => enlarge_control he.2.1 hCA
  · intro ψ
    rw [value ψ]
    exact weak ψ
  · exact hg.mono fun e he => sample_weak hk hs (g e) he.1
  · intro ψ
    rw [value ψ]
    simp only [testWeight_eval _ ψ.continuous]
    exact h.2.2.2.2 ψ ψ.continuous

/-- For the actual periodic sampling, quadratic area growth supplies the
limiting control. Only the discrete surface layer remains as input. -/
theorem smooths_of_layer (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (h : Approximates U S f g) (hf : tsupport f ∩ S ⊆ interior K)
    {A : ℝ} (area : Growth (surfaceMeasure S) A 0)
    {a : ∀ n, Torus n s → ℝ} {B : ℝ}
    (layer : ∀ᶠ n in atTop, Controlled (atoms (position n s) (a n)) (grid s K n) B (mesh n))
    (weak : ∀ ψ : C(Space, ℝ), Tendsto (fun n => (atoms (position n s) (a n)).eval ψ)
      atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure S))) :
    Smooths (Heat.sampling heat hk hs small) a g := by
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have fi := surface_integrable f area
  have limit : Controlled (surfaceWeight S f fi) K (M*A) 0 := by
    refine density_controlled fi f.continuous.measurable (surface_support hf hk)
      fun x r hr hp => ?_
    calc
      _ ≤ ∫⁻ _ in Metric.ball x r, ENNReal.ofReal M ∂surfaceMeasure S := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM y)
      _ = ENNReal.ofReal M * surfaceMeasure S (Metric.ball x r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (A * r^2) := by
        gcongr
        exact area x r hr hp
      _ = ENNReal.ofReal (M*A * r^2) := by rw [← ENNReal.ofReal_mul hM0, mul_assoc]
  have value (ψ : C(Space, ℝ)) :
      (surfaceWeight S f fi).eval ψ = ∫ y, ψ y * f y ∂surfaceMeasure S := by
    have := area.locallyFinite
    have hi : Integrable (fun y => f y * ψ y) (surfaceMeasure S) :=
      (f.continuous.mul ψ.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
    rw [surfaceWeight, density_eval fi f.continuous.measurable
      ψ.continuous.aestronglyMeasurable hi]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨inside,C,hC,geom⟩ := smoothing_of_approximates hk hs h hf layer limit value weak
  exact ⟨inside, C, hC, surfaceWeight S f fi, geom⟩

/-- For a bounded domain, area growth is already known. This applies to
either side and requires chart room only around the tested surface. -/
theorem smooths_frontier (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    {D : Set Space} (hD : BoundedDomain D) (h : Approximates U (frontier D) f g)
    (hf : tsupport f ∩ frontier D ⊆ interior K)
    {a : ∀ n, Torus n s → ℝ} {B : ℝ}
    (layer : ∀ᶠ n in atTop, Controlled (atoms (position n s) (a n)) (grid s K n) B (mesh n))
    (weak : ∀ ψ : C(Space, ℝ), Tendsto (fun n => (atoms (position n s) (a n)).eval ψ)
      atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure (frontier D)))) :
    Smooths (Heat.sampling heat hk hs small) a g := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth hD
  exact smooths_of_layer heat hk hs small h hf area layer weak

/-- Choose the smooth approximations on either open side of a bounded
domain. The hypotheses on the lattice layer are the same for both sides. -/
theorem smooths_both_sides (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    {D : Set Space} (hD : BoundedDomain D) (hf : tsupport f ∩ frontier D ⊆ interior K)
    {a : ∀ n, Torus n s → ℝ} {B : ℝ}
    (layer : ∀ᶠ n in atTop, Controlled (atoms (position n s) (a n)) (grid s K n) B (mesh n))
    (weak : ∀ ψ : C(Space, ℝ), Tendsto (fun n => (atoms (position n s) (a n)).eval ψ)
      atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure (frontier D)))) :
    ∀ V : Set Space, V = D ∨ V = exterior D →
      ∃ u : ℕ → Test, Approximates V (frontier D) f u ∧
        Smooths (Heat.sampling heat hk hs small) a u := by
  intro V hV
  obtain ⟨u,hu⟩ := CommonTrace.both_sides hD.1 (SurfaceGrowth.surface_growth hD) f V hV
  exact ⟨u, hu, smooths_frontier heat hk hs small hD hu hf layer weak⟩

end QuarticField.Infrared
end
