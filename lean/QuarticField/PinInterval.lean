-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalUniqueness

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology

namespace QuarticField.PinInterval
open ExteriorTests Buffered

variable {p : Parameters} {n s R : ℕ} {D : Set Space} {T : State}
  {F H : Field → ℝ} {c δ M : ℝ}

theorem fits (n : ℕ) (hR : 0 < R) (hs : 8*R ≤ side s) :
    TorusChart.Fits n s (cube n R) := by
  intro x hx
  have h := Critical.support_radius_bound hx hR
  have hpos : 0 < Critical.width n R := by unfold Critical.width; positivity
  have hroom := Critical.room (n := n) hs
  omega

private theorem inside_eq (n s R : ℕ) :
    TorusChart.inside (n := n) (s := s) (cube n R) = Critical.inner R := by
  funext i
  apply propext
  rw [TorusChart.inside, Shifted.cube_iff, Critical.inner]
  have hw : (Critical.width n R : ℤ) = (R : ℤ) * 2^(n+1) := by
    simp [Critical.width]
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => (Critical.coord i a).natAbs)
    rw [Geometry.radius,ha]
    have := h a
    omega
  · intro h a
    have := Critical.radius_le.mp (le_refl (Geometry.radius (Critical.coord i))) a
    omega

private theorem local_eq {U : Set Space} (hloc : Measurable[regionSigma U] F)
    {X Y : Field} (he : observe U X = observe U Y) : F X = F Y := by
  obtain ⟨A,_,ha⟩ := hloc (measurableSet_singleton (F Y))
  have hY : observe U Y ∈ A := by
    change Y ∈ observe U ⁻¹' A
    rw [ha]
    exact rfl
  change X ∈ F ⁻¹' {F Y}
  rw [← ha,mem_preimage,he]
  exact hY

private theorem read_eq (p : Parameters) (hR : 0 < R)
    (fit : TorusChart.Fits n s (cube n R))
    (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F) :
    F ∘ torusField n s = (F ∘ boxField n (cube n R)) ∘ (TorusChart.chart fit p).read := by
  funext φ
  apply local_eq hloc
  funext f
  let g := fun x : Site => f.val (point n x) * φ (Critical.wrap n s x)
  have hz (x : Site) (hx : x ∉ cube n R) : g x = 0 := by
    have h0 : f.val (point n x) = 0 := by
      by_contra h
      have ht := f.property (subset_tsupport _ h)
      rw [Metric.mem_ball,dist_zero_right] at ht
      exact hx ((mem_cube hR x).mpr ht)
    simp only [g,h0,zero_mul]
  change mesh n^3 * (∑' x, g x) = _
  rw [tsum_eq_sum hz, ← Finset.sum_coe_sort]
  rfl

/-- The uncut conditional law on a chart gives the pinned expectation
for an arbitrary function of the interior coordinates. -/
theorem kernel_read {I : Type} [Fintype I] {B : Finset Site}
    {J : I → I → ℝ} {h : I → ℝ} (d : BlockChart.Chart p n B J h)
    (G : (↥B → ℝ) → ℝ) (y : Split.Out d.A → ℝ) :
    Split.kernel d.A J h (quad p n I) (quartic p n I) (G ∘ d.read) y =
      ∫ x, G x ∂(pinned p n B (d.pin y)).toMeasure := by
  unfold Split.kernel Split.law
  rw [Reindex.integral d.e (J := Cut.freeBonds n B) (K := Split.Jl d.A J)
    (h := PinOrder.source p n B (d.pin y)) (g := Split.source d.A J h y)
    (r := quad p n ↥B) (l := quartic p n ↥B)
    (s := Split.left d.A (quad p n I)) (m := Split.left d.A (quartic p n I))
    d.bonds (d.fields y) (fun _ => rfl) (fun _ => rfl) (qpos p n)]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg G ?_)
  funext i
  rw [BlockChart.Chart.read, Split.join_left]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) d.e x i

theorem shell_card (n s R : ℕ) :
    (TorusChart.shell n s (cube n R)).card ≤ (cube n (R+1)).card := by
  refine Finset.card_image_le.trans (Finset.card_le_card ?_)
  intro j hj
  apply Shifted.cube_iff.mpr
  intro i
  have h := Shifted.face hj i
  have hp : 0 < (2 : ℤ)^(n+1) := by positivity
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  omega

/-- At fixed radius only the exterior layer needs to be admissible. -/
private theorem bad_zero (p : Parameters) (spin : Inputs.SpinInequalities)
    (hR : 0 < R) (hs : 8*R ≤ side s) :
    Tendsto (fun n => (periodic p n s).toMeasure.real (TorusChart.event (fits n hR hs))ᶜ)
      atTop (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := Cut.periodic_cost p Free.green_bounds spin.finite
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cut_error_vanishes (R+1) ha) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [he] with n hn
  rw [TorusChart.event_eq]
  exact (((hn s).2 (TorusChart.shell n s (cube n R))).2.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (shell_card n s R)) (by norm_num)) (Real.exp_pos _).le)

theorem pin_value (p : Parameters) (hR : 0 < R)
    (fit : TorusChart.Fits n s (cube n R)) (hf : Measurable F)
    (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (y : Split.Out (TorusChart.chart fit p).A → ℝ) :
    let d := TorusChart.chart fit p
    Split.kernel d.A (interaction n adj) (Laplace.constant n s p.field)
      (quad p n _) (quartic p n _) (F ∘ torusField n s) y =
        expectation (pinnedField p n (cube n R) (d.pin y)) F := by
  dsimp only
  rw [read_eq p hR fit hloc]
  refine (kernel_read (TorusChart.chart fit p) (F ∘ boxField n (cube n R)) y).trans ?_
  rw [expectation, pinnedField,
    ProbabilityMeasure.toMeasure_map, integral_map (measurable_boxField _ _).aemeasurable
      hf.aestronglyMeasurable]
  rfl

private theorem finite (p : Parameters) (hR : 0 < R) (hs : 8*R ≤ side s)
    (hD : Metric.ball (0 : Space) (R : ℝ) ⊆ D)
    (hf : Measurable F) (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (hb : ∀ X, |F X| ≤ M) (hc : |c| ≤ M) (hδ : 0 ≤ δ)
    (hpin : ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ)
    (hH : Test01 (chart s ∩ exterior D) H) :
    |(∫ φ, F (torusField n s φ) * H (torusField n s φ) ∂(periodic p n s).toMeasure) -
      c * ∫ φ, H (torusField n s φ) ∂(periodic p n s).toMeasure| ≤
      δ * (∫ φ, H (torusField n s φ) ∂(periodic p n s).toMeasure) +
        2*M*(periodic p n s).toMeasure.real (TorusChart.event (fits n hR hs))ᶜ := by
  let fit := fits n hR hs
  let d := TorusChart.chart fit p
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h := Laplace.constant n s p.field
  let r := quad p n (Torus n s)
  let l := quartic p n (Torus n s)
  let W := fun y : Split.Out d.A → ℝ => H (torusField n s (Split.join d.A 0 y))
  have hw : Measurable W := hH.basic.1.comp ((measurable_torusField _ _).comp
    ((Split.split d.A).symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have hu (y) : |W y| ≤ 1 := (abs_of_nonneg (hH.basic.2 _).1).le.trans (hH.basic.2 _).2
  have he (φ) : W (Split.right d.A φ) = H (torusField n s φ) := by
    let A := TorusChart.inside (n := n) (s := s) (cube n R)
    change H (torusField n s (Split.join A 0 (Split.right A φ))) = _
    unfold A
    rw [inside_eq]
    exact Critical.outer_test hD hH φ
  have hμ : (periodic p n s).toMeasure = LatticeGibbs.Quartic.gibbsMeasure J h r l :=
    Laplace.periodic_eq p n s p.field
  have hm := hf.comp (measurable_torusField n s)
  have hbound (φ) : |(F ∘ torusField n s) φ| ≤ M := hb _
  have eq := Split.block_conditional d.A J h r l (Cut.bonds_symm n) (qpos p n)
    hm hbound hw hu
  simp_rw [he, ← hμ, Function.comp_apply] at eq
  rw [eq]
  refine Critical.weighted_error
    ((Split.kernel_measurable d.A J h r l (qpos p n) hm).comp (Split.right_measurable d.A))
    (hH.basic.1.comp (measurable_torusField n s)) (fun φ => hH.basic.2 _)
    (fun φ => Split.kernel_bound d.A J h r l (qpos p n) hbound (Split.right d.A φ))
    hc hδ (TorusChart.event_meas fit) ?_
  intro φ hφ
  change |Split.kernel d.A J h r l (F ∘ torusField n s) (Split.right d.A φ) - c| ≤ δ
  refine (congrArg (fun m : ℝ => |m - c|)
    (pin_value p hR fit hf hloc (Split.right d.A φ))).trans_le ?_
  exact hpin (d.pin (Split.right d.A φ)) hφ

private theorem periodic_limit (ht : Reference p s T) (hf : ContinuousObservable F) :
    Tendsto (fun n => ∫ φ, F (torusField n s φ) ∂(periodic p n s).toMeasure)
      atTop (𝓝 (expectation T F)) := by
  refine (ht.2.2.2 F hf).congr' (Eventually.of_forall fun n => ?_)
  change (∫ X, F X ∂(torusState p n s).toMeasure) =
    ∫ φ, F (torusField n s φ) ∂(periodic p n s).toMeasure
  rw [torusState, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_torusField _ _).aemeasurable hf.1.aestronglyMeasurable]

/-- Transfer a closed pin interval along any cofinal set of meshes.
The weight is observed in the exterior within the same periodic chart. -/
theorem transfer (spin : Inputs.SpinInequalities) (hR : 0 < R) (hs : 8*R ≤ side s)
    (hD : Metric.ball (0 : Space) (R : ℝ) ⊆ D) (ht : Reference p s T)
    (hf : ContinuousObservable F)
    (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (hδ : 0 ≤ δ)
    (hpin : ∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ) :
    ∀ H, Test01 (chart s ∩ exterior D) H →
      |(∫ X, F X * H X ∂T.toMeasure) - c * expectation T H| ≤ δ * expectation T H := by
  intro H hH
  obtain ⟨M,hb⟩ := hf.2.1
  let B := max M |c|
  have hf' (X) : |F X| ≤ B := (hb X).trans (le_max_left _ _)
  have hc : |c| ≤ B := le_max_right _ _
  have h1 : ContinuousObservable H :=
    ⟨hH.basic.1,⟨1,fun X => (abs_of_nonneg (hH.basic.2 X).1).le.trans (hH.basic.2 X).2⟩,
      fun _ _ hx hy hl => hH.limit hx hy hl⟩
  have h2 : ContinuousObservable (fun X => F X * H X) := by
    refine ⟨hf.1.mul hH.basic.1,⟨M,fun X => ?_⟩,
      fun X Y hx hy hl => (hf.2.2 X Y hx hy hl).mul (hH.limit hx hy hl)⟩
    rw [abs_mul,abs_of_nonneg (hH.basic.2 X).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hH.basic.2 X).2).trans (hb X)
  have hw := periodic_limit ht h1
  have hleft := ((periodic_limit ht h2).sub (hw.const_mul c)).abs
  have herr := (bad_zero p spin hR hs).const_mul (2*B)
  rw [mul_zero] at herr
  have hright := (hw.const_mul δ).add herr
  rw [add_zero] at hright
  obtain ⟨σ,hσ,hσpin⟩ := extraction_of_frequently_atTop hpin
  exact le_of_tendsto_of_tendsto' (hleft.comp hσ.tendsto_atTop) (hright.comp hσ.tendsto_atTop)
    fun i => finite p hR hs hD hf.1 hloc hf' hc hδ (hσpin i) hH

end QuarticField.PinInterval
end
