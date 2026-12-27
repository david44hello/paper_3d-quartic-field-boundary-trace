-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inner
public import QuarticField.Influence

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff

namespace QuarticField.Critical
open Cut Inputs BoundaryCost LatticeGibbs.Quartic

variable {p : Parameters} {n s R : ℕ} {U : ℝ}

abbrev Exterior (n s R : ℕ) := Split.Out (inner (n := n) (s := s) R) → ℝ

def upper (n s R : ℕ) : Exterior n s R := fun _ => threshold (mesh n)

theorem upper_good (n s R : ℕ) : upper n s R ∈ good n s R := by
  intro i _
  exact (abs_of_nonneg (Real.rpow_pos_of_pos (mesh_pos n) _).le).le

theorem upper_order (p : Parameters) (hs : 8*R ≤ side s)
    {y : Exterior n s R} (hy : y ∈ good n s R) :
    Association.Related (conditioned p n s R y) (conditioned p n s R (upper n s R)) := by
  refine Association.uncut (J := bonds n s R) (r := fun _ => 6*mesh n + mesh n^3*bareCritical p n)
    (l := fun _ => p.coupling * mesh n^3) (bonds_nn _ _ _)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) ?_
  intro i
  unfold field Split.source
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : adj i.val j.val
  · exact mul_le_mul_of_nonneg_left (abs_le.mp (hy j (cross_shell hs i j h).1)).2
      (Cut.bonds_nonneg n _ _)
  · simp [interaction,h]

theorem conditioned_prob (p : Parameters) (y : Exterior n s R) :
    IsProbabilityMeasure (conditioned p n s R y) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))

theorem conditioned_coord (p : Parameters) (y : Exterior n s R) (j : Core n s R) :
    Integrable (fun φ => φ j) (conditioned p n s R y) := by
  simpa only [pow_one,conditioned,volumeLaw] using integrable_coord_pow (bonds n s R) (field n s R y)
    (fun _ => 6*mesh n + mesh n^3*bareCritical p n) (fun _ => p.coupling * mesh n^3)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) j 1

def liftSite (j : Core n s R) : Site := coord j.val

theorem lift_inj : Function.Injective (liftSite (n := n) (s := s) (R := R)) :=
  fun _ _ h => Subtype.ext (coord_injective h)

def localWeight {k : ℕ} (f : Fin k → Test) (i : Fin k) (j : Core n s R) :=
  mesh n^3 * f i (point n (liftSite j))

theorem local_mass {k : ℕ} (f : Fin k → Test) (i : Fin k) {M : ℝ}
    (hm : ∀ n B, (∑ j : ↥(B : Finset Site), mesh n^3 * f i (point n j.val)) ≤ M) :
    (∑ j : Core n s R, localWeight f i j) ≤ M := by
  have h := hm n (Finset.univ.image (liftSite (n := n) (s := s) (R := R)))
  rw [Finset.sum_coe_sort _ (fun z => mesh n^3 * f i (point n z)),
    Finset.sum_image lift_inj.injOn] at h
  exact h

def readMean (p : Parameters) (F : Field → ℝ) (y : Exterior n s R) :=
  Split.kernel (inner R) (interaction n adj) 0 (fun _ => 6*mesh n + mesh n^3*bareCritical p n)
    (fun _ => p.coupling * mesh n^3) (F ∘ torusField n s) y

theorem local_read {k : ℕ} {f : Fin k → Test} (hR : 8 ≤ R) (hs : 8*R ≤ side s)
    (h : ∀ i z, f i (point n z) ≠ 0 → Geometry.radius z ≤ half n R)
    (x : Core n s R → ℝ) (y : Exterior n s R) :
    (fun i => torusField n s (Split.join (inner R) x y) (f i)) = smear (localWeight f) x := by
  funext i
  let B := Finset.univ.image (liftSite (n := n) (s := s) (R := R))
  unfold torusField smear
  rw [tsum_eq_sum (s := B) (fun z hz => ?_)]
  · unfold B
    rw [Finset.sum_image lift_inj.injOn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mesh n^3 * (f i (point n (liftSite j)) *
      Split.join (inner R) x y (wrap n s (coord j.val))) = _
    rw [wrap_coord,Split.join_left,localWeight,mul_assoc]
  · suffices f i (point n z) = 0 by rw [this,zero_mul]
    by_contra hn
    let w : Geometry.Box (half n R) := ⟨z,(Geometry.mem_cube _ _).mpr (h i z hn)⟩
    exact hz (Finset.mem_image.mpr ⟨sample n s R (by omega) hs w,
      Finset.mem_univ _, sample_coord (by omega) hs w⟩)

/-- Every good exterior is compared to the same constant pins at the
critical scale. Only sites seen by the smears need a mean estimate. -/
theorem local_gap (spin : SpinInequalities) (add : EnlargeMean)
    (hR : 8 ≤ R) (hs : 8*R ≤ side s)
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U))
    {k : ℕ} {f : Fin k → Test} {g : (Fin k → ℝ) → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (mg : Monotone g) (hg : ContDiff ℝ ∞ g) {A : ℝ}
    (ha : ∀ z, |g z| ≤ A ∧ ‖fderiv ℝ g z‖ ≤ A)
    (h : ∀ i z, f i (point n z) ≠ 0 → Geometry.radius z ≤ half n R)
    {y : Exterior n s R} (hy : y ∈ good n s R) :
    let F := fun X : Field => g (fun i => X (f i))
    |readMean p F y - readMean p F (upper n s R)| ≤
      A * (∑ i, ∑ j : Core n s R, localWeight f i j) * (2*U) := by
  let u := upper n s R
  have := conditioned_prob p y
  have := conditioned_prob p u
  let w := localWeight (n := n) (s := s) (R := R) f
  have hw (i j) : 0 ≤ w i j := mul_nonneg (pow_pos (mesh_pos n) _).le (hf _ _)
  have hb (i j) (hne : w i j ≠ 0) :
      spinMean (conditioned p n s R u) j - spinMean (conditioned p n s R y) j ≤ 2*U := by
    let z : Geometry.Box (half n R) :=
      ⟨liftSite j, (Geometry.mem_cube _ _).mpr (h i _ (right_ne_zero_of_mul hne))⟩
    have he : sample n s R (by omega) hs z = j :=
      lift_inj (sample_coord (by omega) hs z)
    have hu' := good_mean spin add hR hs hu (upper_good n s R) z
    have hy' := good_mean spin add hR hs hu hy z
    rw [he] at hu' hy'
    linarith only [(abs_le.mp hu').2,(abs_le.mp hy').1]
  have hm : Measurable (fun x => g (smear w x)) :=
    hg.continuous.measurable.comp (by unfold smear; fun_prop)
  have hi (v : Exterior n s R) :
      Integrable (fun x => g (smear w x)) (conditioned p n s R v) := by
    have := conditioned_prob p v
    exact Integrable.of_bound hm.aestronglyMeasurable A
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (ha _).1)
  have ho := upper_order p hs hy
  dsimp only [readMean, Split.kernel, Function.comp_apply]
  simp_rw [local_read hR hs h]
  change |(∫ x, g (smear w x) ∂conditioned p n s R y) -
    ∫ x, g (smear w x) ∂conditioned p n s R u| ≤ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (ho.monotone hm (mg.comp (monotone_smear hw)) (hi y) (hi u)))]
  exact cylinder_gap ho hg (fun z => (ha z).2) (fun z => (ha z).1) hw
    (conditioned_coord p y) (conditioned_coord p u) hb

theorem support_radius_bound {z : Site} (h : z ∈ cube n R) (hr : 0 < R) :
    Geometry.radius z ≤ width n R := by
  have hx := (mem_cube hr z).mp h
  rw [← physical n R] at hx
  rw [radius_le]
  intro i
  have hi := (norm_le_pi_norm (point n z) i).trans hx.le
  rw [point,Real.norm_eq_abs,abs_mul,abs_of_pos (mesh_pos n)] at hi
  have he : |(z i : ℝ)| ≤ (width n R:ℝ) := le_of_mul_le_mul_left hi (mesh_pos n)
  have he' : |z i| ≤ (width n R:ℤ) := by exact_mod_cast he
  rw [← Int.natCast_natAbs] at he'
  exact_mod_cast he'

theorem bad_bound (spin : SpinInequalities) {C : ℝ} (hc : 0 ≤ C) (hm : mesh n ≤ 1)
    (hb : -C ≤ mesh n * bareCritical p n) (s R : ℕ) :
    (critLaw p n s).real (goodEvent n s R)ᶜ ≤ remainder (secondConstant p.coupling C) R n := by
  have := law_prob p n s
  let J := interaction n (@adj (ZMod (period n s)) _)
  have nn : ∀ i j, 0 ≤ J i j := Cut.bonds_nonneg n
  have sym : ∀ i j, J i j = J j i := Cut.bonds_symm n
  have row : ∀ i, ∑ j, J i j ≤ 6*mesh n := fun i => Cut.bonds_le _ _ _
  have comp := spin.finite _ J _ _ (bareCritical p n) (mesh_pos n) p.positive sym nn
  have bad := critical_bad (mesh_pos n) hm p.positive hc hb sym nn row comp (shell n s R)
  have ha := mesh_pos n
  have hi : 1 ≤ (mesh n ^ 4)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ ha.le hm)
  refine (measureReal_mono (μ := critLaw p n s) (bad_subset n s R) (measure_ne_top _ _)).trans (bad.trans ?_)
  refine le_trans ?_ (remainder_bound _ _ _ s hm)
  exact (le_mul_of_one_le_left (by positivity) hi).trans (le_add_of_nonneg_left (by positivity))

/-- The good-data oscillation and the bad probability are uniform over
all enclosing tori. The fine mesh threshold may depend on the radius. -/
theorem oscillation (spin : SpinInequalities) (add : EnlargeMean) (hz : CriticalScales p)
    {F : Field → ℝ} (hf : IncreasingCylinder F) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ s, 8*R ≤ side s →
      (critLaw p n s).real (goodEvent n s R)ᶜ ≤ δ ∧
      ∀ y ∈ good n s R, |readMean p F y - readMean p F (upper n s R)| ≤ δ := by
  obtain ⟨C,hC,ht⟩ := hz
  obtain ⟨k,f,g,hf,mg,hg,⟨A,hA⟩,rfl⟩ := hf
  have ha := (norm_nonneg _).trans (hA 0).2
  choose r hr hs using fun i => fixed_support (f i)
  choose M hM using fun i => smear_mass (f i) (hf i)
  let d := fun R : ℕ => Real.sqrt (8*C^2/(R:ℝ))
  have hd' : Tendsto d atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (tendsto_natCast_atTop_atTop.const_div_atTop (8*C^2)).sqrt
  have hlim : Tendsto (fun R => A * (∑ i, M i) * (2*d R)) atTop (𝓝 0) := by
    simpa using (hd'.const_mul 2).const_mul (A * ∑ i, M i)
  filter_upwards [eventually_ge_atTop 8,hlim.eventually (gt_mem_nhds hd),
    eventually_all.mpr (fun i => eventually_ge_atTop (2*r i))] with R hR hδ hlarge
  filter_upwards [ht,mesh_small.eventually (gt_mem_nhds zero_lt_one),
    (remainder_small R (constant_pos p.coupling C)).eventually (gt_mem_nhds hd)] with n hn hn' he
  obtain ⟨hb,G,_,_,hG,hu⟩ := hn
  have hq : 1 ≤ R/4 := by omega
  obtain ⟨u,hU,hU'⟩ := hu (R/4) hq
  have hq' : 0 < ((R/4:ℕ):ℝ) := by exact_mod_cast hq
  have hpos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hscale : (R:ℝ) ≤ 8*((R/4:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 8*(R/4) by omega)
  have hupp : u^2 ≤ 8*C^2/R := by
    refine hU'.trans ((mul_le_mul_of_nonneg_left (hG _ hq) hC.le).trans ?_)
    rw [← mul_div_assoc,div_le_div_iff₀ hq' hpos]
    linarith only [mul_le_mul_of_nonneg_left hscale (sq_nonneg C)]
  have hun : u ≤ d R := (le_abs_self u).trans (by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hupp)
  intro s hside
  refine ⟨(bad_bound spin hC.le hn'.le hb s R).trans he.le, fun y hy => ?_⟩
  have supp (i z) (hz : f i (point n z) ≠ 0) : Geometry.radius z ≤ half n R := by
    apply (support_radius_bound (hs i n z hz) (hr i)).trans
    rw [width,half,pow_succ,← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by simpa [mul_comm] using hlarge i)
  refine (local_gap spin add hR hside hU hf mg hg hA supp hy).trans (le_trans ?_ hδ.le)
  have hw (i : Fin k) (j : Core n s R) : 0 ≤ localWeight f i j :=
    mul_nonneg (pow_pos (mesh_pos n) _).le (hf _ _)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => local_mass f i (hM i)) ha)
    (mul_nonneg zero_le_two ((abs_nonneg _).trans (good_mean spin add hR hside hU hy
      (Geometry.center _))))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hun zero_le_two)
    (mul_nonneg ha (Finset.sum_nonneg fun i _ =>
      (Finset.sum_nonneg fun j _ => hw i j).trans (local_mass f i (hM i))))

theorem bad_zero (spin : SpinInequalities) (hz : CriticalScales p) (s R : ℕ) :
    Tendsto (fun n => (critLaw p n s).real (goodEvent n s R)ᶜ) atTop (𝓝 0) := by
  obtain ⟨C,hC,ht⟩ := hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (remainder_small R (constant_pos p.coupling C)) (Eventually.of_forall fun _ =>
      measureReal_nonneg) ?_
  filter_upwards [ht,mesh_small.eventually (gt_mem_nhds zero_lt_one)] with n hn ha
  exact bad_bound spin hC.le ha.le hn.1 s R

theorem critical_limit {T : State} (ht : Reference p s T) (h0 : p.field = 0)
    (hd : PeriodicMass.diagonalBound p s p.mass) (hm : Tendsto (adjusted p) atTop (𝓝 p.mass))
    {F : Field → ℝ} (hf : ContinuousObservable F) :
    Tendsto (fun n => ∫ φ, F (torusField n s φ) ∂critLaw p n s) atTop
      (𝓝 (expectation T F)) := by
  let G := fun n => F ∘ torusField n s
  obtain ⟨M,hM⟩ := hf.2.1
  have hmove := PeriodicMass.move hd hm G (C := M^2) (Eventually.of_forall fun n => by
    have hi : AEStronglyMeasurable (G n) (PeriodicMass.torus p s n p.mass).toMeasure :=
      (hf.1.comp (measurable_torusField n s)).aestronglyMeasurable
    have hb (φ) : ‖G n φ ^ 2‖ ≤ M^2 := by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _) _
    refine ⟨(memLp_two_iff_integrable_sq hi).mpr
      (Integrable.of_bound (hi.pow 2) _ (ae_of_all _ hb)), ?_⟩
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (PeriodicMass.torus p s n p.mass).toMeasure)
        (ae_of_all _ hb))
  have hfix : Tendsto (fun n => ∫ φ, G n φ ∂(PeriodicMass.torus p s n p.mass).toMeasure)
      atTop (𝓝 (expectation T F)) := by
    refine (ht.2.2.2 F hf).congr' (Eventually.of_forall fun n => ?_)
    change (∫ X, F X ∂(torusState p n s).toMeasure) =
      ∫ φ, G n φ ∂(PeriodicMass.torus p s n p.mass).toMeasure
    rw [torusState,ProbabilityMeasure.toMeasure_map,integral_map
      (measurable_torusField _ _).aemeasurable hf.1.aestronglyMeasurable,PeriodicMass.torus,
      show ({p with mass := p.mass, field := 0} : Parameters) = p by rw [← h0]]
    rfl
  simpa only [periodic_eq,sub_add_cancel,zero_add,G,Function.comp_apply] using hmove.add hfix

theorem read_bound {F : Field → ℝ} {M : ℝ} (p : Parameters) (hb : ∀ X, |F X| ≤ M)
    (y : Exterior n s R) : |readMean p F y| ≤ M :=
  Split.kernel_bound _ _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (fun φ => hb (torusField n s φ)) y

theorem weighted_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f w : Ω → ℝ} (hf : Measurable f) (hw : Measurable w) (hw' : ∀ x, w x ∈ Icc (0:ℝ) 1)
    {M δ c : ℝ} (hb : ∀ x, |f x| ≤ M) (hc : |c| ≤ M) (hd : 0 ≤ δ)
    {S : Set Ω} (hs : MeasurableSet S) (h : ∀ x ∈ S, |f x - c| ≤ δ) :
    |(∫ x, f x * w x ∂μ) - c * ∫ x, w x ∂μ| ≤ (δ * ∫ x, w x ∂μ) + 2*M*μ.real Sᶜ := by
  have hi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hw' x).1]; exact (hw' x).2)
  have hj : Integrable (fun x => f x * w x) μ := hi.bdd_mul hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hk : Integrable (Sᶜ.indicator fun _ => 2*M) μ := (integrable_const _).indicator hs.compl
  rw [← integral_const_mul,← integral_sub hj (hi.const_mul c),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.const_mul δ).add hk) (ae_of_all _ fun x => ?_)).trans ?_
  · change ‖f x * w x - c * w x‖ ≤ δ * w x + Sᶜ.indicator (fun _ => 2*M) x
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hw' x).1]
    by_cases hx : x ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx),add_zero]
      exact mul_le_mul_of_nonneg_right (h x hx) (hw' x).1
    rw [indicator_of_mem (mem_compl hx)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw' x).2).trans
      ((abs_sub _ _).trans ((add_le_add (hb x) hc).trans
        (by linarith only [mul_nonneg hd (hw' x).1])))
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul δ) hk, integral_const_mul, integral_indicator hs.compl,
      setIntegral_const, smul_eq_mul,mul_comm (μ.real Sᶜ)]

end QuarticField.Critical
end
