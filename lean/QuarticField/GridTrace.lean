-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SmoothCoordinates
public import QuarticField.GridSurface
public import QuarticField.AreaLower
public import QuarticField.AreaSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.GridSurface
open Infrared SharpEnergy

variable {S D K : Set Space} {s n d : ℕ}

/-- Split the Euclidean surface area among the active torus representatives. -/
def masses (S : Set Space) (s n : ℕ) : Torus n s → ℝ :=
  AreaSplit.mass (Infrared.position n s) (active n s S) (mesh n) S

/-- Evaluate the surface test at a Euclidean nearest point, retaining the
original lattice site for the spin. -/
def smears {S : Set Space} (hS : IsCompact S) (s : ℕ) (f : Test) (n : ℕ) (i : Torus n s) :=
  masses S s n i * f (projection n s hS i)

theorem frontier_compact (hD : BoundedDomain D) : IsCompact (frontier D) :=
  hD.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem masses_nonneg (S : Set Space) (s n : ℕ) (i : Torus n s) : 0 ≤ masses S s n i :=
  AreaSplit.mass_nonneg _ _ _ _ _

theorem masses_inactive {i : Torus n s} (hi : i ∉ active n s S) :
    masses S s n i = 0 :=
  AreaSplit.mass_inactive (position n s) (active n s S) (mesh n) hi

/-- The denominator counts exactly the active sites in the closed Euclidean
ball of radius four mesh steps. -/
theorem split_count (n s : ℕ) (S : Set Space) (x : Space) :
    AreaSplit.count (position n s) (active n s S) (mesh n) x = (count n s S x : ℝ) :=
  AreaSplit.count_eq_card _ _ _ _

/-- The split mass on an active site, with the grid multiplicity as denominator. -/
theorem masses_eq_integral {i : Torus n s} (hi : i ∈ active n s S) :
    masses S s n i = ∫ x,
      (if Surface.euclideanDist (position n s i) x ≤ 4 * mesh n then (1 : ℝ) else 0) /
        (count n s S x : ℝ) ∂surfaceMeasure S := by
  simp only [masses, AreaSplit.mass, AreaSplit.share, split_count, Set.indicator,
    AreaSplit.patch, mem_ofPred_eq, hi, true_and]

theorem split_cover (hS : IsCompact S) (hs : S ⊆ chart s) :
    ∀ᶠ n in atTop, ∀ x ∈ S, 1 ≤ AreaSplit.count (position n s) (active n s S) (mesh n) x := by
  filter_upwards [count_bounds hS hs] with n hn
  intro x hx
  rw [split_count]
  exact_mod_cast (hn x hx).1

/-- The total mass is exactly the surface area once the grid covers the surface. -/
theorem sum_masses (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) :
    ∀ᶠ n in atTop, ∑ i, masses (frontier D) s n i = (surfaceMeasure (frontier D)).real univ := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth hD
  filter_upwards [split_cover (frontier_compact hD) hs] with n hn
  exact AreaSplit.sum_mass (frontier_compact hD) area hn

/-- Two-sided bounds uniform over all active sites. The lower bound
uses the actual area at the chosen nearest point and the overlap count. -/
theorem masses_bounds (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ i ∈ active n s (frontier D),
      c * mesh n ^ 2 ≤ masses (frontier D) s n i ∧
      masses (frontier D) s n i ≤ C * mesh n ^ 2 := by
  obtain ⟨A,hA,area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨b,δ,hb,hδ,lower⟩ := AreaLower.surface_lower_bounded hD
  have hS := frontier_compact hD
  refine ⟨b / 25^3, 25 * A + 1, by positivity, by positivity, ?_⟩
  filter_upwards [split_cover hS hs, Cut.mesh_small.eventually (gt_mem_nhds hδ)] with n hn hδn
  intro i hi
  obtain ⟨hp,hd⟩ := projection_spec_E hS hi
  have overlap (x) (_ : x ∈ frontier D) :
      AreaSplit.count (position n s) (active n s (frontier D)) (mesh n) x ≤ 25^3 := by
    rw [split_count]
    exact_mod_cast count_le n s (frontier D) x
  exact ⟨AreaSplit.mass_lower hS area (mesh_pos n) hn overlap hi hp hd
      (lower _ hp _ (mesh_pos n) hδn.le),
    (AreaSplit.mass_upper hS hA area (mesh_pos n) hn i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))⟩

/-- Uniform quadratic ball bounds at and above the mesh, before and
after projection. -/
theorem masses_growth (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      Growth (atoms (position n s) (masses (frontier D) s n)).total (25*A) (mesh n) ∧
      Growth (atoms (projection n s (frontier_compact hD))
        (masses (frontier D) s n)).total (49*A) (mesh n) := by
  obtain ⟨A,hA,area⟩ := SurfaceGrowth.surface_growth hD
  have hS := frontier_compact hD
  refine ⟨A,hA,?_⟩
  filter_upwards [split_cover hS hs] with n hn
  exact ⟨AreaSplit.mass_growth hS hA area hn,
    AreaSplit.projected_mass_growth (p := projection n s hS) hS hA area hn
      (fun i hi => (projection_spec hS hi).2)⟩

/-- Weak area convergence, before and after projecting the grid sites. -/
theorem masses_weak (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) (ψ : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (position n s) (masses (frontier D) s n)).eval ψ)
      atTop (𝓝 (∫ x, ψ x ∂surfaceMeasure (frontier D))) ∧
    Tendsto (fun n => (atoms (projection n s (frontier_compact hD))
      (masses (frontier D) s n)).eval ψ)
      atTop (𝓝 (∫ x, ψ x ∂surfaceMeasure (frontier D))) := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth hD
  have hS := frontier_compact hD
  have cov := split_cover hS hs
  exact ⟨AreaSplit.weak hS area Cut.mesh_small cov ψ,
    AreaSplit.weak_projected (p := fun n => projection n s hS) hS area Cut.mesh_small cov
      (Eventually.of_forall fun _ _ hi => projection_spec hS hi) ψ⟩

/-- Bounded data on the surface only need to be continuous relative to
the surface outside an area-null set for this transport limit. -/
theorem weighted_weak (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    {b : Space → ℝ} {B : ℝ} (hb : ∀ x ∈ frontier D, |b x| ≤ B)
    (hc : ∀ᵐ x ∂surfaceMeasure (frontier D), ContinuousWithinAt b (frontier D) x)
    (ψ : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (position n s)
      (fun i => masses (frontier D) s n i * b (projection n s (frontier_compact hD) i))).eval ψ)
      atTop (𝓝 (∫ x, ψ x * b x ∂surfaceMeasure (frontier D))) := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth hD
  have hS := frontier_compact hD
  rw [show (fun x => ψ x * b x) = (fun x => b x * ψ x) from funext fun _ => mul_comm _ _]
  exact AreaSplit.weak_smear (p := fun n => projection n s hS)
    hS area Cut.mesh_small (split_cover hS hs)
    (Eventually.of_forall fun _ _ hi => projection_spec hS hi) hb hc ψ

theorem smears_weak (hD : BoundedDomain D) (hs : frontier D ⊆ chart s) (f : Test)
    (ψ : C(Space, ℝ)) :
    Tendsto (fun n => (atoms (position n s) (smears (frontier_compact hD) s f n)).eval ψ)
      atTop (𝓝 (∫ x, ψ x * f x ∂surfaceMeasure (frontier D))) := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact weighted_weak hD hs (b := f) (B := B) (fun x _ => by simpa using hB x)
    (ae_of_all _ fun _ => f.continuous.continuousWithinAt) ψ

/-- Eventual support in the chart grid and one quadratic coefficient for
the absolute masses of a fixed signed surface smear. -/
theorem smears_controlled (hD : BoundedDomain D) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K) (f : Test) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      Controlled (atoms (position n s) (smears (frontier_compact hD) s f n))
        (grid s K n) C (mesh n) := by
  obtain ⟨A,hA,area⟩ := SurfaceGrowth.surface_growth hD
  obtain ⟨B,hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hS := frontier_compact hD
  refine ⟨25 * B * A, ?_⟩
  filter_upwards [split_cover hS (room.trans (interior_subset.trans hs)),
    eventually_active_subset s hS isOpen_interior room] with n hn hsites
  have hgrid (i) (hi : i ∈ active n s (frontier D)) : position n s i ∈ grid s K n :=
    ⟨interior_subset (hsites i hi), mem_range_self i⟩
  let v := fun i => f (projection n s hS i)
  exact ⟨AreaSplit.carrier (S := frontier D) (z := position n s) (a := mesh n) hgrid v,
    AreaSplit.growth hS hA area hn (v := v) hB0 (fun i _ => by
      simpa only [Real.norm_eq_abs] using hB (projection n s hS i))⟩

variable {family : Set State} {γ : TraceMap} {p : Parameters} {Q T : State}
  {f : ℕ → Test} {U : Set Space}

/-- The actual surface smear and any approximating sequence for that
test satisfy the two-scale hypotheses of the periodic energy estimate. -/
theorem smears_smooths (hD : BoundedDomain D) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    {b : Test} {u : ℕ → Test} (hu : Approximates U (frontier D) b u) :
    Smooths (Heat.sampling heat hk hs small) (smears (frontier_compact hD) s b) u := by
  obtain ⟨_,layer⟩ := smears_controlled hD hs room b
  exact smooths_frontier heat hk hs small hD hu (inter_subset_right.trans room) layer
    (smears_weak hD (room.trans (interior_subset.trans hs)) b)

/-- One family of coordinate tests determines all the lattice weights.
Every finite continuous function of these coordinates with values in
the unit interval admits one local approximation for both laws. -/
theorem smooth_coordinates (h : SharpTrace D family γ) (hD : BoundedDomain D)
    (hT : T ∈ family) (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) :
    ∃ f : ℕ → Test, DenseOnSurface (frontier D) f ∧ CommonTrace.Carries D family f γ ∧
      ∀ {d : ℕ} (j : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ), Continuous G →
      (∀ z, G z ∈ Icc 0 1) → ∀ W : Set Space, IsOpen W → frontier D ⊆ W →
      ∀ ε : ℝ, 0 < ε →
      ∃ V : Field → ℝ, ContinuousObservable V ∧ (∀ X, V X ∈ Icc 0 1) ∧
        Measurable[regionSigma W] V ∧
        (∫ X, |V X - G (fun i => γ X (j i))| ∂T.toMeasure) ≤ ε ∧
        ∀ᶠ n in atTop, (∫ φ, |V (torusField n s φ) -
          G (fun i => smear (smears (frontier_compact hD) s (f (j i)) n) φ)|
          ∂(periodic p n s).toMeasure) ≤ ε := by
  obtain ⟨f,hd,carry,localize⟩ := h.smooth_coordinates hD hT heat hk hs small dom spin bump hq ht
  refine ⟨f,hd,carry,?_⟩
  exact localize (fun i => smears (frontier_compact hD) s (f i))
    (fun _ => inter_subset_right.trans room) (fun i => smears_controlled hD hs room (f i))
    (fun i => smears_weak hD (room.trans (interior_subset.trans hs)) (f i))

/-- Read each lattice coordinate from the field using a fixed measurable
left inverse of the periodic field map. -/
def observations (hS : IsCompact S) (s : ℕ) (f : ℕ → Test) (j : Fin d → ℕ)
    (n : ℕ) (X : Field) (i : Fin d) : ℝ :=
  smear (smears hS s (f (j i)) n) ((RecoverSpin.recover n s).choose X)

theorem observations_measurable (hS : IsCompact S) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (n : ℕ) : Measurable (observations hS s f j n) := by
  refine Measurable.of_eval fun i => ?_
  exact (show Measurable (smear (smears hS s (f (j i)) n)) by unfold smear; fun_prop).comp
    (RecoverSpin.recover n s).choose_spec.1

theorem observations_torusField (hS : IsCompact S) (s : ℕ) (f : ℕ → Test)
    (j : Fin d → ℕ) (n : ℕ) (φ : Torus n s → ℝ) :
    observations hS s f j n (torusField n s φ) =
      fun i => smear (smears hS s (f (j i)) n) φ := by
  funext i
  rw [observations, (RecoverSpin.recover n s).choose_spec.2 φ]

/-- On either side a single choice of smoothed coordinate sequences works
for every finite list. The field observables on the discrete laws are
exactly the recovered lattice smears. -/
theorem approximated (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (hU : U = D ∨ U = exterior D) :
    ∃ u : ℕ → ℕ → Test, (∀ i, Approximates U (frontier D) (f i) (u i)) ∧
      ∀ {d : ℕ} (j : Fin d → ℕ),
        JointTrace.Approximated (fun n => torusState p n s) T
          (observations (frontier_compact hD) s f j)
          (fun X i => γ X (j i)) (fun r i => u (j i) r) := by
  choose u hu using fun i =>
    CommonTrace.both_sides hD.1 (SurfaceGrowth.surface_growth hD) (f i) U hU
  refine ⟨u,hu,?_⟩
  intro d j
  have hS := frontier_compact hD
  have hy : Measurable (fun X i => γ X (j i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hγ
  refine ⟨fun n => (observations_measurable hS s f j n).aemeasurable, hy.aemeasurable,
    ?_, fun i => carry (j i) U hU (u (j i)) (hu (j i)) T hT⟩
  intro i
  exact tilted_probability hk dom spin bump hq (smears_smooths hD heat hk hs room small (hu (j i)))
    (fun n X => observations hS s f j n X i)
    (fun n => (measurable_pi_apply i).comp (observations_measurable hS s f j n))
    (fun n φ => congrFun (observations_torusField hS s f j n φ) i)

/-- Push an observable of the field and its recovered coordinates back to
the periodic spin law without changing the expectation. -/
theorem integral_observations (hS : IsCompact S) (p : Parameters) (s : ℕ)
    (f : ℕ → Test) (j : Fin d → ℕ) (n : ℕ) {H : Field → (Fin d → ℝ) → ℝ}
    (hm : Measurable (Function.uncurry H)) :
    (∫ X, H X (observations hS s f j n X) ∂(torusState p n s).toMeasure) =
      ∫ φ, H (torusField n s φ) (fun i => smear (smears hS s (f (j i)) n) φ)
        ∂(periodic p n s).toMeasure := by
  have hv : Measurable (fun X => H X (observations hS s f j n X)) :=
    hm.comp (measurable_id.prodMk (observations_measurable hS s f j n))
  rw [torusState, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_torusField _ _).aemeasurable hv.aestronglyMeasurable]
  simp only [observations_torusField]

/-- Finite joint convergence for any bounded joint observable whose
modulus in the vector is uniform over the field on each bounded ball. -/
theorem joint (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (j : Fin d → ℕ) {H : Field → (Fin d → ℝ) → ℝ}
    (hH : JointTrace.JointObservable H)
    (hu : ∀ R ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ X z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
      dist z w ≤ δ → |H X z - H X w| ≤ ε) :
    Tendsto (fun n => ∫ φ, H (torusField n s φ)
      (fun i => smear (smears (frontier_compact hD) s (f (j i)) n) φ)
      ∂(periodic p n s).toMeasure) atTop (𝓝 (∫ X, H X (fun i => γ X (j i)) ∂T.toMeasure)) := by
  obtain ⟨_,_,ha⟩ := approximated carry hγ hD hT heat hk hs room small dom spin bump hq
    (Or.inl rfl)
  exact (JointTrace.joint ht.2 (ha j) hH hu).congr' (Eventually.of_forall fun n =>
    integral_observations (frontier_compact hD) p s f j n hH.measurable)

/-- In particular, a product of a bulk observable with a bounded
continuous test of the finite trace vector needs no separate modulus. -/
theorem joint_product (carry : CommonTrace.Carries D family f γ)
    (hγ : Measurable γ) (hD : BoundedDomain D) (hT : T ∈ family)
    (heat : Heat.LineEstimate) (hk : IsCompact K) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) (hq : Reference (FieldTilt.zero p) s Q)
    (ht : Reference p s T) (j : Fin d → ℕ) {F : Field → ℝ} (hf : ContinuousObservable F)
    {G : (Fin d → ℝ) → ℝ} (hg : Continuous G) {M : ℝ} (hM : ∀ z, |G z| ≤ M) :
    Tendsto (fun n => ∫ φ, F (torusField n s φ) *
      G (fun i => smear (smears (frontier_compact hD) s (f (j i)) n) φ)
      ∂(periodic p n s).toMeasure) atTop
      (𝓝 (∫ X, F X * G (fun i => γ X (j i)) ∂T.toMeasure)) := by
  obtain ⟨_,_,ha⟩ := approximated carry hγ hD hT heat hk hs room small dom spin bump hq
    (Or.inl rfl)
  exact (JointTrace.product ht.2 (ha j) hf hg hM).congr' (Eventually.of_forall fun n =>
    integral_observations (H := fun X z => F X * G z) (frontier_compact hD) p s f j n
      ((hf.1.comp measurable_fst).mul (hg.measurable.comp measurable_snd)))

end QuarticField.GridSurface
end
