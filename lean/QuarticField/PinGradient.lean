-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GibbsKernel
public import QuarticField.FKG
public import QuarticField.RowResponse
public import QuarticField.Rows
public import QuarticField.CylinderGap

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.PinGradient

open LatticeGibbs.Quartic QuarticField.Affine MvPolynomial
variable {I : Type} [Fintype I]
variable (J : I → I → ℝ) (h r l g : I → ℝ)
variable {F : (I → ℝ) → ℝ} {B : ℝ}

/-- A bounded measurable observable can multiply the tilted density even
after differentiating it. The two endpoint fields dominate locally. -/
theorem raw_deriv (hl : ∀ i, 0 < l i) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B)
    (s : ℝ) :
    HasDerivAt (fun t => ∫ φ, W J h r l g 0 t φ * F φ)
      (∫ φ, W J h r l g 0 s φ * (eval φ (slope g 0) * F φ)) s := by
  let d (t : ℝ) (φ : I → ℝ) := W J h r l g 0 t φ * (eval φ (slope g 0) * F φ)
  have hi (t : ℝ) : Integrable (d t) := by
    have hm := (integrable_weight_mul_eval J (move h g t) (move r 0 t) l hl
      (slope g 0)).mul_bdd hf.aestronglyMeasurable (c := B)
        (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
    simpa only [d, W, Pi.mul_apply, mul_assoc] using hm
  let bound := fun φ => |d (s+1) φ| + |d (s-1) φ|
  have hdom : Integrable bound := (hi _).abs.add (hi _).abs
  have hw (t : ℝ) : Integrable (fun φ => W J h r l g 0 t φ * F φ) :=
    Split.bounded_weight _ _ _ _ hl hf hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one)
    (F := fun t φ => W J h r l g 0 t φ * F φ) (F' := d) (bound := bound)
    (Eventually.of_forall fun t => (hw t).aestronglyMeasurable)
    (hw s) (hi s).aestronglyMeasurable ?_ hdom ?_).2
  · refine ae_of_all _ fun φ t ht => ?_
    have hp (v : ℝ) : 0 < W J h r l g 0 v φ := weight_pos _ _ _ _ _
    simp only [bound, d, Real.norm_eq_abs, abs_mul, abs_of_pos (hp _), ← add_mul]
    exact mul_le_mul_of_nonneg_right (dominates J h r l g 0 ht φ) (by positivity)
  · refine ae_of_all _ fun φ t _ => ?_
    have ha : HasDerivAt (fun v : ℝ => v * eval φ (slope g 0)) (eval φ (slope g 0)) t :=
      hasDerivAt_mul_const _
    simp only [d, Affine.shift]
    convert (ha.exp.const_mul (weight J h r l φ)).mul_const (F φ) using 1
    ring

def cov (μ : Measure (I → ℝ)) (G F : (I → ℝ) → ℝ) :=
  (∫ φ, G φ * F φ ∂μ) - (∫ φ, G φ ∂μ) * (∫ φ, F φ ∂μ)

theorem linear_cov (μ : Measure (I → ℝ))
    (hi : ∀ i, Integrable (fun φ => φ i) μ)
    (hp : ∀ i, Integrable (fun φ => φ i * F φ) μ) :
    cov μ (Laplace.M g) F = ∑ i, g i * cov μ (fun φ => φ i) F := by
  have h1 (i : I) (_ : i ∈ Finset.univ) := (hi i).const_mul (g i)
  have h2 (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun φ => g i * φ i * F φ) μ := by
    simpa only [mul_assoc] using (hp i).const_mul (g i)
  simp only [cov, Laplace.M, Finset.sum_mul]
  rw [integral_finsetSum _ h2, integral_finsetSum _ h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc, integral_const_mul, mul_sub]

theorem coord_int (hl : ∀ i, 0 < l i) (i : I) :
    Integrable (fun φ => φ i) (gibbsMeasure J h r l) := by
  simpa only [eval_X] using integrable_eval J h r l hl (X i)

theorem coord_mul_int (hl : ∀ i, 0 < l i) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B)
    (i : I) : Integrable (fun φ => φ i * F φ) (gibbsMeasure J h r l) :=
  (coord_int J h r l hl i).mul_bdd hf.aestronglyMeasurable (c := B)
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)

/-- Exact response to any signed linear field direction, without a
regularity assumption on the observable beyond bounded measurability. -/
theorem response (hl : ∀ i, 0 < l i) (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B)
    (s : ℝ) :
    let μ := gibbsMeasure J (move h g s) r l
    HasDerivAt (fun t => ∫ φ, F φ ∂gibbsMeasure J (move h g t) r l)
      (∑ i, g i * cov μ (fun φ => φ i) F) s := by
  dsimp only
  rw [← linear_cov g _ (coord_int J _ r l hl) (coord_mul_int J _ r l hl hf hb)]
  have hd := raw_deriv J h r l g hl hf hb s
  have hz := moment_deriv J h r l g 0 hl 1 s
  simp only [map_one, mul_one, W, Laplace.stationary, Laplace.slope_eq] at hd hz
  have hn := (partitionFn_pos J (move h g s) r l hl).ne'
  simp only [cov, integral_gibbsMeasure _ _ _ _ hl, gibbsMean, partitionFn]
  convert hd.div hz hn using 1
  unfold partitionFn at hn
  field_simp

section Pins
open Split
variable (A : I → Prop) [DecidablePred A] [DecidableEq (Out A)]

theorem source_add (y : Out A → ℝ) (z : Out A) (t : ℝ) :
    source A J h (Cut.addField y z t) =
      move (source A J h y) (fun u => J u.val z.val) t := by
  ext u
  simp [source, move, Cut.addField, mul_add, Finset.sum_add_distrib, mul_ite]
  ring

/-- Differentiate the everywhere-defined conditional expectation at a
prescribed pin configuration. F sees only free coordinates. -/
theorem pin_deriv (hl : ∀ i, 0 < l i) {G : (In A → ℝ) → ℝ}
    (hf : Measurable G) (hb : ∀ φ, |G φ| ≤ B) (y : Out A → ℝ) (z : Out A) :
    HasDerivAt (fun t => ∫ φ, G φ ∂Split.law A J h r l (Cut.addField y z t))
      (∑ u : In A, J u.val z.val * cov (Split.law A J h r l y) (fun φ => φ u) G) 0 := by
  have hd := response (Jl A J) (source A J h y) (left A r) (left A l)
    (fun u => J u.val z.val) (fun i => hl i.val) hf hb 0
  have he : ∀ a b : In A → ℝ, move a b 0 = a := by intros; ext; simp [move]
  simp only [Split.law, source_add, he] at hd ⊢
  exact hd

end Pins

section Sensitivity

variable {b : I → ℝ}

/-- Bounds for changes of one free spin, in counting coordinates. -/
def CoordLip (F : (I → ℝ) → ℝ) (b : I → ℝ) : Prop :=
  ∀ (x : I → ℝ) (i : I) (t : ℝ), |F (Cut.addField x i t) - F x| ≤ b i * |t|

omit [Fintype I] in
theorem CoordLip.of_partials
    (hd : ∀ (x : I → ℝ) (i : I) (u : ℝ), ∃ d,
      HasDerivAt (fun t => F (Cut.addField x i t)) d u ∧ |d| ≤ b i) :
    CoordLip F b := by
  intro x i t
  have he : Cut.addField x i 0 = x := by ext; simp [Cut.addField]
  simpa only [he] using Laplace.increment (f := fun u => F (Cut.addField x i u))
    (t := t) (C := b i) (fun u _ => hd x i u)

omit [Fintype I] in
theorem CoordLip.nonneg (hF : CoordLip F b) (i : I) : 0 ≤ b i := by
  simpa only [abs_one, mul_one] using (abs_nonneg _).trans (hF 0 i 1)

/-- Telescope through one spin at a time. -/
theorem CoordLip.ordered (hF : CoordLip F b) {x y : I → ℝ} (hxy : x ≤ y) :
    |F y - F x| ≤ Laplace.M b y - Laplace.M b x := by
  let z (S : Finset I) (i : I) := if i ∈ S then y i else x i
  have aux (S : Finset I) :
      |F (z S) - F x| ≤ Laplace.M b (z S) - Laplace.M b x := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show z ∅ = x by ext; simp [z]]
      simp
    | @insert i S hi ih =>
      have he : z (insert i S) = Cut.addField (z S) i (y i - x i) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [z, hi, Cut.addField]
        simp [z, hj, Cut.addField]
      have hm : Laplace.M b (z (insert i S)) =
          Laplace.M b (z S) + b i * (y i - x i) := by
        rw [he]
        simp [Laplace.M, Cut.addField, mul_add, Finset.sum_add_distrib, mul_ite]
      have hs := hF (z S) i (y i - x i)
      rw [← he, abs_of_nonneg (sub_nonneg.mpr (hxy i))] at hs
      exact (abs_sub_le _ (F (z S)) _).trans ((add_le_add hs ih).trans_eq (by rw [hm]; ring))
  simpa only [show z Finset.univ = y by ext; simp [z]] using aux Finset.univ

/-- The signed FKG argument with unbounded linear envelopes. -/
theorem cov_le_row (nn : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B) (hF : CoordLip F b) (j : I) :
    let μ := gibbsMeasure J h r l
    |cov μ (fun φ => φ j) F| ≤ Laplace.row μ b j := by
  let μ := gibbsMeasure J h r l
  let M := Laplace.M b
  let Xj := fun φ : I → ℝ => φ j
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J h r l hl
  have assoc : Association.Related μ μ := Association.uncut nn hl le_rfl
  have hi : Integrable M μ :=
    integrable_finsetSum _ fun i _ => (coord_int J h r l hl i).const_mul (b i)
  have hj : Integrable Xj μ := coord_int J h r l hl j
  have hji : Integrable (fun φ => Xj φ * M φ) μ := by
    simp only [Xj, M, Laplace.M, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    simpa only [mul_left_comm (b i)] using (integrable_pair J h r l hl j i).const_mul (b i)
  have hfi : Integrable F μ := Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hb φ)
  have hjf : Integrable (fun φ => Xj φ * F φ) μ := coord_mul_int J h r l hl hf hb j
  have hm : Measurable M := by unfold M Laplace.M; fun_prop
  have mj : Monotone Xj := fun _ _ hxy => hxy j
  have hp : Monotone (fun φ => M φ + F φ) := by
    intro x y hxy
    have hd : -(M y - M x) ≤ F y - F x := (abs_le.mp (hF.ordered hxy)).1
    linarith only [hd]
  have hn : Monotone (fun φ => M φ - F φ) := by
    intro x y hxy
    have hd : F y - F x ≤ M y - M x := (abs_le.mp (hF.ordered hxy)).2
    linarith only [hd]
  have hp' := assoc.fkg (f := Xj) (g := fun φ => M φ + F φ)
    (measurable_pi_apply j) (hm.add hf) mj hp hj (hi.add hfi)
    (by simp only [mul_add]; exact hji.add hjf)
  have hn' := assoc.fkg (f := Xj) (g := fun φ => M φ - F φ)
    (measurable_pi_apply j) (hm.sub hf) mj hn hj (hi.sub hfi)
    (by simp only [mul_sub]; exact hji.sub hjf)
  have he : Laplace.row μ b j = cov μ Xj M := by
    have hcm : cov μ Xj M = cov μ M Xj := by
      unfold cov
      rw [mul_comm (∫ φ, Xj φ ∂μ)]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [hcm, linear_cov b μ (coord_int J h r l hl) (fun i => integrable_pair J h r l hl i j)]
    rfl
  change |cov μ Xj F| ≤ Laplace.row μ b j
  rw [he, cov, cov, abs_le]
  simp only [mul_add, mul_sub] at hp' hn'
  rw [integral_add hi hfi, integral_add hji hjf] at hp'
  rw [integral_sub hi hfi, integral_sub hji hjf] at hn'
  constructor <;> linarith only [hp', hn']

end Sensitivity

section Domination

/-- The only spin input used here is the signed-field covariance
comparison. The reference integral has the same free sites and zero field. -/
theorem cov_le_zero (spin : Inputs.SpinInequalities) (p : Parameters) (n : ℕ)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hf : Measurable F) (hb : ∀ φ, |F φ| ≤ B) {b : I → ℝ} (hF : CoordLip F b) (u : I) :
    |cov (Cut.volumeLaw J h (mesh n) p.coupling (p.bare n)) (fun φ => φ u) F| ≤
      ∑ i, b i * Surface.pair J (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) i u := by
  refine (cov_le_row J h (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    nn (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) hf hb hF u).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (spin.covariance I J _ _ (p.bare n) (mesh_pos n) p.positive sym nn h i u).2 (hF.nonneg i)

open Split
variable (A : I → Prop) [DecidablePred A] [DecidableEq (Out A)]

def prediction (p : Parameters) (n : ℕ) (G : (In A → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ φ, G φ ∂Split.law A J h (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3) y

omit [DecidableEq (Out A)] in
/-- This is the conditional kernel from the disintegration formula for
the full observable obtained by restriction to the free sites. -/
theorem prediction_kernel (p : Parameters) (n : ℕ) (G : (In A → ℝ) → ℝ) (y : Out A → ℝ) :
    prediction J h A p n G y = Split.kernel A J h (fun _ => diagonal p n)
      (fun _ => p.coupling * mesh n ^ 3) (fun φ => G (left A φ)) y := by
  simp only [prediction, Split.kernel, (projections A _ y).1]

/-- Finite pin derivative bound. Each free coordinate carries its own
Lipschitz constant and each crossing bond its actual coupling. -/
theorem pin_bound (spin : Inputs.SpinInequalities) (p : Parameters) (n : ℕ)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    {G : (In A → ℝ) → ℝ} (hf : Measurable G) (hb : ∀ φ, |G φ| ≤ B)
    {b : In A → ℝ} (hF : CoordLip G b) (y : Out A → ℝ) (z : Out A) :
    ∃ d, HasDerivAt (fun t => prediction J h A p n G (Cut.addField y z t)) d 0 ∧
      |d| ≤ ∑ u : In A, J u.val z.val *
        ∑ i, b i * Surface.pair (Jl A J) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) i u := by
  refine ⟨_, pin_deriv J h (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3) A
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) hf hb y z, ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (nn _ _)]
  exact mul_le_mul_of_nonneg_left (cov_le_zero (Jl A J) (source A J h y) spin p n
    (fun i j => sym i.val j.val) (fun i j => nn i.val j.val) hf hb hF u) (nn _ _)

end Domination

section Layer
open Split QuarticField.Geometry
variable {n s : ℕ} {m ρ : Torus n s → ℝ} {c D U C : ℝ}

abbrev Free (m : I → ℝ) := {i : I // m i = 0}
abbrev Fixed (m : I → ℝ) := {i : I // m i ≠ 0}

/-- The full torus with the support of the surface measure fixed. The
background field can have either sign and can vary from site to site. -/
def layerMean (p : Parameters) (m h : Torus n s → ℝ)
    (G : (Free m → ℝ) → ℝ) (y : Fixed m → ℝ) :=
  prediction (interaction n adj) h (fun i => m i = 0) p n G y

theorem free_collar (p : Parameters)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (u : Free m) :
    (∑ i : Free m, Surface.weight ρ i.val *
      Surface.pair (Jl (fun x => m x = 0) (interaction n adj))
        (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) i u) ≤ U * ρ u.val := by
  refine le_trans (le_of_eq ?_) (collar u.val)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => m x = 0)
    (fun x => Surface.weight ρ x * Surface.dirichlet p m x u.val)]
  have hz (i : Fixed m) : Surface.dirichlet p m i.val u.val = 0 := by
    simp [Surface.dirichlet, Surface.pinnedPair, i.property]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Surface.dirichlet, Surface.pinnedPair, dite_eq_left i.property, dite_eq_left u.property]
  rfl

theorem free_degree (z : Fixed m) :
    (∑ u : Free m, interaction n adj u.val z.val) ≤ 6 * mesh n := by
  simp_rw [fun u : Free m => Cut.bonds_symm n u.val z.val]
  have hd := degree z.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => m x = 0)
    (interaction n adj z.val)] at hd
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Cut.bonds_nonneg n z.val i.val)).trans_eq hd

/-- S21. The derivative in counting coordinates costs at most a
constant times the mass of that pin, uniformly over all pin values. -/
theorem layer_bound (spin : Inputs.SpinInequalities) (p : Parameters)
    (h : Torus n s → ℝ) (geom : Surface.Layer m ρ c D) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    {G : (Free m → ℝ) → ℝ} (hf : Measurable G) (hb : ∀ φ, |G φ| ≤ B)
    (hF : CoordLip G (fun _ => C * mesh n ^ 3)) (y : Fixed m → ℝ) (z : Fixed m) :
    ∃ d, HasDerivAt (fun t => layerMean p m h G (Cut.addField y z t)) d 0 ∧
      |d| ≤ (24 * C * U / c) * m z.val := by
  have hw : CoordLip G (fun i => C * Surface.weight ρ i.val) := by
    intro x i t
    exact (hF x i t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Surface.weight_one i.val (geom.positive _) (geom.upper _)) hC) (abs_nonneg _))
  obtain ⟨d, hd, hb'⟩ := pin_bound (interaction n adj) h (fun x => m x = 0) spin p n
    (Cut.bonds_symm n) (Cut.bonds_nonneg n) hf hb hw y z
  have ha := mesh_pos n
  have hc := geom.pos
  refine ⟨d, hd, hb'.trans ?_⟩
  calc
    _ ≤ ∑ u : Free m, interaction n adj u.val z.val * (C * (U * (4 * mesh n))) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases he : adj u.val z.val
      · refine mul_le_mul_of_nonneg_left ?_ (Cut.bonds_nonneg n _ _)
        simp only [mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((free_collar p collar u).trans
          (mul_le_mul_of_nonneg_left (geom.edge _ _ u.property z.property he) hU)) hC
      · simp [interaction, he]
    _ ≤ (6 * mesh n) * (C * (U * (4 * mesh n))) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (free_degree z) (by positivity)
    _ = (24 * C * U / c) * (c * mesh n ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom.lower _ z.property) (by positivity)

end Layer

section Cylinders
open BoundaryCost
open scoped ContDiff
variable {k : ℕ} {g₀ : (Fin k → ℝ) → ℝ} {w : Fin k → I → ℝ} {L : ℝ}

/-- Signed tests are allowed. The sup norm of the column of sampling
weights is the cost of changing one free spin. -/
theorem cylinder_lip (hg : ContDiff ℝ ∞ g₀) (hl : ∀ x, ‖fderiv ℝ g₀ x‖ ≤ L)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ j i, |w j i| ≤ a i) :
    CoordLip (fun φ => g₀ (smear w φ)) (fun i => L * a i) := by
  intro x i t
  have hL := (norm_nonneg _).trans (hl 0)
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable (by simp) z) (fun z _ => hl z)
    (convex_univ (𝕜 := ℝ)) (Set.mem_univ (smear w x))
    (Set.mem_univ (smear w (Cut.addField x i t)))
  rw [Real.norm_eq_abs] at hm
  rw [mul_assoc]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (ha i) (abs_nonneg t))]
  intro j
  have he : smear w (Cut.addField x i t) j = smear w x j + w j i * t := by
    simp [smear, Cut.addField, mul_add, Finset.sum_add_distrib, mul_ite]
  rw [Pi.sub_apply, he, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw j i) (abs_nonneg _)

variable {n s : ℕ} {m ρ : Torus n s → ℝ} {c D U T : ℝ}

/-- S21 for smooth cylinders of finitely many signed lattice averages.
The cell volume a³ occurs in the sampling weights. -/
theorem cylinder_layer (spin : Inputs.SpinInequalities) (p : Parameters)
    (h : Torus n s → ℝ) (geom : Surface.Layer m ρ c D) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (hg : ContDiff ℝ ∞ g₀) (hb : ∀ x, |g₀ x| ≤ B) (hl : ∀ x, ‖fderiv ℝ g₀ x‖ ≤ L)
    {w : Fin k → Free m → ℝ} (hT : 0 ≤ T) (hw : ∀ j i, |w j i| ≤ T * mesh n ^ 3)
    (y : Fixed m → ℝ) (z : Fixed m) :
    ∃ d, HasDerivAt (fun t =>
      layerMean p m h (fun φ => g₀ (smear w φ)) (Cut.addField y z t)) d 0 ∧
      |d| ≤ (24 * (L * T) * U / c) * m z.val := by
  have hL := (norm_nonneg _).trans (hl 0)
  have hm : Measurable (smear w) := by unfold smear; fun_prop
  have hF := cylinder_lip hg hl (a := fun _ => T * mesh n ^ 3)
    (fun _ => mul_nonneg hT (pow_pos (mesh_pos n) 3).le) hw
  exact layer_bound spin p h geom hU (mul_nonneg hL hT) collar (G := fun φ => g₀ (smear w φ))
    (hg.continuous.measurable.comp hm) (fun x => hb (smear w x))
    (by simpa only [mul_assoc] using hF) y z

end Cylinders

section Increments
variable {b : I → ℝ}

omit [Fintype I] in
theorem CoordLip.of_zero
    (hd : ∀ (x : I → ℝ) (i : I), ∃ d,
      HasDerivAt (fun t => F (Cut.addField x i t)) d 0 ∧ |d| ≤ b i) :
    CoordLip F b := by
  apply CoordLip.of_partials
  intro x i u
  obtain ⟨d, hd', hbd⟩ := hd (Cut.addField x i u) i
  refine ⟨d, ?_, hbd⟩
  have he (v : ℝ) :
      Cut.addField (Cut.addField x i u) i (v - u) = Cut.addField x i v := by
    ext j
    by_cases hj : j = i
    · subst j; simp [Cut.addField]
    simp [Cut.addField, hj]
  let f : ℝ → ℝ := fun v => v - u
  have hp : HasDerivAt (fun t => F (Cut.addField (Cut.addField x i u) i t)) d
      (f u) := by simpa only [f, sub_self] using hd'
  simpa only [Function.comp_def, f, he, mul_one] using
    hp.comp u ((hasDerivAt_id' u).sub_const u)

omit [Fintype I] in
theorem CoordLip.of_zero_with (inst : DecidableEq I)
    (hd : ∀ (x : I → ℝ) (i : I), ∃ d,
      HasDerivAt (fun t => F (@Cut.addField I inst x i t)) d 0 ∧ |d| ≤ b i) :
    CoordLip F b := by
  rw [show inst = (fun i j => Classical.propDecidable (i = j)) from Subsingleton.elim _ _] at hd
  exact CoordLip.of_zero hd

/-- Finite changes in all pins are controlled in the weighted ℓ¹ norm. -/
theorem CoordLip.bound (hF : CoordLip F b) (x y : I → ℝ) :
    |F x - F y| ≤ ∑ i, b i * |x i - y i| := by
  refine (abs_sub_le _ (F (x ⊔ y)) _).trans ?_
  rw [abs_sub_comm (F x)]
  refine (add_le_add (hF.ordered (le_sup_left : x ≤ x ⊔ y))
    (hF.ordered (le_sup_right : y ≤ x ⊔ y))).trans_eq ?_
  simp only [Laplace.M, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change b i * max (x i) (y i) - b i * x i + (b i * max (x i) (y i) - b i * y i) = _
  rcases le_total (x i) (y i) with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]; ring

theorem CoordLip.continuous (hF : CoordLip F b) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : I → ℝ => ∑ i, b i * |y i - x i|) := by fun_prop
  have hu (y) : ‖F y - F x‖ ≤ ∑ i, b i * |y i - x i| := by
    rw [Real.norm_eq_abs]; exact hF.bound y x
  exact squeeze_zero (fun y => norm_nonneg _) hu
    (by simpa using hc.continuousAt (x := x) |>.tendsto)

variable {n s : ℕ} {m ρ : Torus n s → ℝ} {c D U C : ℝ}

/-- The uniform gradient estimate also supplies the coordinate bounds
needed when the predictor itself is the observable in another Gibbs law. -/
theorem layer_lip (spin : Inputs.SpinInequalities) (p : Parameters)
    (h : Torus n s → ℝ) (geom : Surface.Layer m ρ c D) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    {G : (Free m → ℝ) → ℝ} (hf : Measurable G) (hb : ∀ φ, |G φ| ≤ B)
    (hF : CoordLip G (fun _ => C * mesh n ^ 3)) :
    CoordLip (layerMean p m h G) (fun z => (24 * C * U / c) * m z.val) :=
  CoordLip.of_zero_with inferInstance (layer_bound spin p h geom hU hC collar hf hb hF)

end Increments

section Conditional
open Split
variable {n s : ℕ} {m : Torus n s → ℝ} {G : (Free m → ℝ) → ℝ}

theorem layer_bounded (p : Parameters) (h : Torus n s → ℝ)
    (hb : ∀ x, |G x| ≤ B) (y : Fixed m → ℝ) : |layerMean p m h G y| ≤ B := by
  rw [layerMean, prediction_kernel]
  exact kernel_bound _ _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (fun φ => hb (left (fun i => m i = 0) φ)) y

theorem layer_measurable (p : Parameters) (h : Torus n s → ℝ)
    (hf : Measurable G) : Measurable (layerMean p m h G) := by
  have he := funext (prediction_kernel (interaction n adj) h (fun i => m i = 0) p n G)
  unfold layerMean
  rw [he]
  exact kernel_measurable _ _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (hf.comp (left_measurable _))

/-- The bounded predictor tested against an arbitrary bounded function
of the pins under the original periodic law. No collar input is needed. -/
theorem periodic_conditional (p : Parameters) (hf : Measurable G) (hb : ∀ x, |G x| ≤ B)
    {H : (Fixed m → ℝ) → ℝ} {K : ℝ} (hh : Measurable H) (hk : ∀ y, |H y| ≤ K) :
    let A := fun i => m i = 0
    (∫ φ, G (left A φ) * H (right A φ) ∂(periodic p n s).toMeasure) =
      ∫ φ, layerMean p m (fun _ => mesh n ^ 3 * p.field) G (right A φ) * H (right A φ)
        ∂(periodic p n s).toMeasure := by
  let A := fun i => m i = 0
  have ht := block_conditional A (interaction n adj) (fun _ => mesh n ^ 3 * p.field)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    (Cut.bonds_symm n) (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (F := fun φ => G (left A φ)) (hf.comp (left_measurable A))
    (fun φ => hb (left A φ)) hh hk
  simpa only [periodic, QuarticField.law, coe_gibbsLaw, add_zero, layerMean,
    prediction_kernel, A] using ht

end Conditional

end QuarticField.PinGradient
end
