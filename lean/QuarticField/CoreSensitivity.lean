-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedPinsResponse
public import QuarticField.LocalSpin
public import QuarticField.Ramps
public import QuarticField.TestedApprox

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.CoreSensitivity
open PinGradient RecoverSpin SoftOrder GridSurface

variable {n s R : ℕ} {B : Finset Site} {m ρ : Torus n s → ℝ}
  {F : Field → ℝ} {C D c U M : ℝ}

/-- Core and signed predictor in the original, uncompleted geometry. -/
def core (D : Set Space) (R n : ℕ) : Finset Site :=
  (cube n R).filter fun x => point n x ∈ D ∧ x ∉ siteActive n (frontier D)

def extreme (b : Bool) (n : ℕ) : ℝ :=
  if b then (mesh n)⁻¹ else -(mesh n)⁻¹

def localPins (b : Bool) (n R : ℕ) (B : Finset Site) (X : Field) : Pins B :=
  fun j => if j.val ∈ cube n R then X (spinTest n j.val) / mesh n ^ 3 else extreme b n

def predict (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site) (F : Field → ℝ)
    (X : Field) : ℝ :=
  ∫ x, signed b F (boxField n B x) ∂(pinned p n B (localPins b n R B X)).toMeasure

def v (p : Parameters) (b : Bool) (D : Set Space) (F : Field → ℝ) (R n : ℕ) : Field → ℝ :=
  predict p b n R (core D R n) F

def FreeCore (B : Finset Site) (m : Torus n s → ℝ) : Prop :=
  ∀ x ∈ B, m (Critical.wrap n s x) = 0

def PinsOn (R : ℕ) (B : Finset Site) (m : Torus n s → ℝ) : Prop :=
  ∀ x ∈ exteriorSites B, x ∈ cube n R → m (Critical.wrap n s x) ≠ 0

/-- Inside the cube consult only the specified layer spins. The other
exterior neighbours of the core remain fixed at the chosen extreme. -/
def boundary (b : Bool) (R : ℕ) (B : Finset Site) (m : Torus n s → ℝ)
    (onLayer : PinsOn R B m) (y : Fixed m → ℝ) : Pins B :=
  fun j => if h : j.val ∈ cube n R then
    y ⟨Critical.wrap n s j.val, onLayer _ j.property h⟩ else extreme b n

/-- Direct signed Gibbs prediction on B as a function of the full layer. -/
def pinPrediction (p : Parameters) (b : Bool) (R : ℕ) (B : Finset Site) (m : Torus n s → ℝ)
    (F : Field → ℝ) (onLayer : PinsOn R B m) (y : Fixed m → ℝ) : ℝ :=
  ∫ x, signed b F (boxField n B x) ∂(pinned p n B (boundary b R B m onLayer y)).toMeasure

theorem predict_torus (p : Parameters) (b : Bool) (onLayer : PinsOn R B m)
    (F : Field → ℝ) (φ : Torus n s → ℝ) :
    predict p b n R B F (torusField n s φ) =
      pinPrediction p b R B m F onLayer (fun z => φ z.val) := by
  have he : localPins b n R B (torusField n s φ) =
      boundary b R B m onLayer (fun z => φ z.val) := by
    ext j
    by_cases hj : j.val ∈ cube n R
    · rw [localPins, ite_eq_left hj, CommonTrace.one_site, boundary, dite_eq_left hj]
    simp [localPins, boundary, hj]
  rw [predict, he]
  rfl

theorem v_torus (p : Parameters) (b : Bool) (D : Set Space)
    (F : Field → ℝ) (onLayer : PinsOn R (core D R n) m) (φ : Torus n s → ℝ) :
    v p b D F R n (torusField n s φ) =
      pinPrediction p b R (core D R n) m F onLayer (fun z => φ z.val) :=
  predict_torus p b onLayer F φ

theorem pinPrediction_bound (p : Parameters) (b : Bool) (onLayer : PinsOn R B m)
    (hb : ∀ X, |F X| ≤ M) (y : Fixed m → ℝ) :
    |pinPrediction p b R B m F onLayer y| ≤ M := by
  have h (x : ↥B → ℝ) : |signed b F (boxField n B x)| ≤ M := by
    cases b <;> simpa only [signed, Bool.false_eq_true, ite_false, ite_true,
      Pi.neg_apply, abs_neg] using hb (boxField n B x)
  simpa only [pinPrediction, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := (pinned p n B (boundary b R B m onLayer y)).toMeasure)
      (f := fun x => signed b F (boxField n B x)) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x))

theorem core_fit (fit : TorusChart.Fits n s (cube n R)) (sub : B ⊆ cube n R) :
    TorusChart.Fits n s B := fun i hi => fit i (sub hi)

def includeFree (hB : FreeCore B m) (i : ↥B) : Free m :=
  ⟨Critical.wrap n s i.val, hB _ i.property⟩

theorem include_injective (fit : TorusChart.Fits n s B) (hB : FreeCore B m) :
    Function.Injective (includeFree hB) := by
  intro i j he
  exact Subtype.ext ((fit.free i).symm.trans
    ((congrArg (fun x : Free m => Critical.coord x.val) he).trans (fit.free j)))

/-- The core need not be all the free sites inside the cube. Every
core bond occurs with the same coefficient in the zero-pin torus. -/
theorem pair_le (add : Inputs.AddBonds) (p : Parameters) (fit : TorusChart.Fits n s B)
    (hB : FreeCore B m) (i u : ↥B) :
    Surface.pair (Cut.freeBonds n B) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) i u ≤
    Surface.pair (Split.Jl (fun x => m x = 0) (interaction n adj)) (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) (includeFree hB i) (includeFree hB u) :=
  add ↥B (Free m) (includeFree hB) (Cut.freeBonds n B)
    (Split.Jl (fun x => m x = 0) (interaction n adj)) (fun _ => diagonal p n)
    (p.coupling * mesh n ^ 3) (include_injective fit hB)
    (mul_pos p.positive (pow_pos (mesh_pos n) _))
    (fun x y => Cut.bonds_symm n x.val y.val) (fun x y => Cut.bonds_symm n x.val y.val)
    (fun x y => Cut.bonds_nonneg n x.val y.val) (fun x y => Cut.bonds_nonneg n x.val y.val)
    (fun x y => (FixedPinsResponse.box_bonds fit x y).le) i u

private theorem sum_le {V : Type} [Fintype V] (e : ↥B → V) (hi : Function.Injective e)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) : (∑ i, g (e i)) ≤ ∑ i, g i := by
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)

theorem core_collar (pair : Inputs.PairInequalities) (add : Inputs.AddBonds)
    (p : Parameters) (fit : TorusChart.Fits n s B) (hB : FreeCore B m)
    (geom : Surface.Layer m ρ c D)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (u : ↥B) :
    (∑ i : ↥B, Surface.weight ρ (includeFree hB i).val *
      Surface.pair (Cut.freeBonds n B) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) i u)
      ≤ U * ρ (includeFree hB u).val := by
  let H := Surface.pair (Split.Jl (fun x => m x = 0) (interaction n adj))
    (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
  have hw (i) : 0 ≤ Surface.weight ρ i :=
    (pow_pos (mesh_pos n) 3).le.trans (Surface.weight_one i (geom.positive i) (geom.upper i))
  have hn (i : Free m) : 0 ≤ H i (includeFree hB u) :=
    pair.positive (Free m) (Split.Jl (fun x => m x = 0) (interaction n adj))
      (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
      (fun x y => Cut.bonds_symm n x.val y.val) (fun x y => Cut.bonds_nonneg n x.val y.val)
      (mul_pos p.positive (pow_pos (mesh_pos n) _)) i (includeFree hB u)
  refine le_trans ?_ (free_collar p collar (includeFree hB u))
  refine le_trans ?_ (sum_le (includeFree hB) (include_injective fit hB)
    (fun i => Surface.weight ρ i.val * H i (includeFree hB u)) (fun i => mul_nonneg (hw _) (hn i)))
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pair_le add p fit hB i u) (hw _)

section Response
variable (p : Parameters) (b : Bool)

/-- The direction induced by one pin has a crossing bond at each
adjacent core site, and is zero outside the observed neighbourhood. -/
def direction (R : ℕ) (B : Finset Site) (z : Fixed m) (i : ↥B) :=
  if Critical.coord z.val ∈ cube n R ∧ Critical.coord z.val ∈ exteriorSites B then
    interaction n adj (Critical.wrap n s i.val) z.val else 0

theorem direction_le (R : ℕ) (B : Finset Site) (z : Fixed m) (i : ↥B) :
    0 ≤ direction R B z i ∧
      direction R B z i ≤ interaction n adj (Critical.wrap n s i.val) z.val := by
  unfold direction
  split
  · exact ⟨Cut.bonds_nonneg _ _ _, le_rfl⟩
  exact ⟨le_rfl, Cut.bonds_nonneg _ _ _⟩

theorem source_add (fit : TorusChart.Fits n s (cube n R)) (sub : B ⊆ cube n R)
    (onLayer : PinsOn R B m) (y : Fixed m → ℝ) (z : Fixed m) (t : ℝ) :
    PinOrder.source p n B (boundary b R B m onLayer (Cut.addField y z t)) =
      Affine.move (PinOrder.source p n B (boundary b R B m onLayer y)) (direction R B z) t := by
  ext i
  let x := Critical.coord z.val
  have edge (j : ↥(exteriorSites B)) :
      interaction n adj i.val j.val * boundary b R B m onLayer (Cut.addField y z t) j =
        interaction n adj i.val j.val * boundary b R B m onLayer y j +
          (if j.val = x then t * direction R B z i else 0) := by
    by_cases hj : j.val ∈ cube n R
    · let w : Fixed m := ⟨Critical.wrap n s j.val, onLayer _ j.property hj⟩
      have hw : w = z ↔ j.val = x := by
        constructor
        · intro h
          exact (fit.free ⟨j.val,hj⟩).symm.trans
            (congrArg (fun a : Fixed m => Critical.coord a.val) h)
        intro h
        exact Subtype.ext ((congrArg (Critical.wrap n s) h).trans (Critical.wrap_coord _))
      rw [boundary, dite_eq_left hj, boundary, dite_eq_left hj]
      change _ * Cut.addField y z t w = _ * y w + _
      rw [Cut.addField, mul_add]
      by_cases h : j.val = x
      · have hin : Critical.coord z.val ∈ cube n R ∧ Critical.coord z.val ∈ exteriorSites B :=
          show x ∈ cube n R ∧ x ∈ exteriorSites B from ⟨h ▸ hj, h ▸ j.property⟩
        rw [ite_eq_left (hw.mpr h), ite_eq_left h, direction, ite_eq_left hin,
          TorusChart.bond i _ (core_fit fit sub), h, show x = Critical.coord z.val from rfl,
          mul_comm t]
      rw [ite_eq_right (mt hw.mp h), ite_eq_right h, mul_zero]
    rw [boundary, dite_eq_right hj, boundary, dite_eq_right hj]
    by_cases h : j.val = x
    · have hn : ¬(Critical.coord z.val ∈ cube n R ∧ Critical.coord z.val ∈ exteriorSites B) :=
        fun hh => hj (h.symm ▸ hh.1)
      rw [ite_eq_left h, direction, ite_eq_right hn, mul_zero, add_zero]
    rw [ite_eq_right h, add_zero]
  have hs : (∑ j : ↥(exteriorSites B), if j.val = x then t * direction R B z i else 0) =
      t * direction R B z i := by
    by_cases hx : x ∈ exteriorSites B
    · rw [Finset.sum_eq_single_of_mem (⟨x,hx⟩ : ↥(exteriorSites B)) (Finset.mem_univ _)]
      · exact ite_eq_left rfl
      intro j _ hj
      exact ite_eq_right (fun he => hj (Subtype.ext he))
    have hn : ¬(Critical.coord z.val ∈ cube n R ∧ Critical.coord z.val ∈ exteriorSites B) :=
      fun hh => hx hh.2
    simp [direction, hn]
  simp only [PinOrder.source, Affine.move, edge, Finset.sum_add_distrib, hs, add_assoc]

theorem derivative (fit : TorusChart.Fits n s (cube n R)) (sub : B ⊆ cube n R)
    (onLayer : PinsOn R B m) (hf : Measurable (signed b F)) (hb : ∀ X, |signed b F X| ≤ M)
    (y : Fixed m → ℝ) (z : Fixed m) :
    let μ := (pinned p n B (boundary b R B m onLayer y)).toMeasure
    HasDerivAt (fun t => pinPrediction p b R B m F onLayer (Cut.addField y z t))
      (∑ i : ↥B, direction R B z i * cov μ (fun φ => φ i) (fun φ => signed b F (boxField n B φ))) 0 := by
  let h := PinOrder.source p n B (boundary b R B m onLayer y)
  let r := fun _ : ↥B => diagonal p n
  let l := fun _ : ↥B => p.coupling * mesh n ^ 3
  have hd := PinGradient.response (Cut.freeBonds n B) h r l (direction R B z)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (F := fun φ => signed b F (boxField n B φ)) (hf.comp (measurable_boxField n B))
    (fun φ => hb (boxField n B φ)) 0
  have h0 : Affine.move h (direction R B z) 0 = h := by ext; simp [Affine.move]
  rw [h0] at hd
  have he (t : ℝ) :
      (pinned p n B (boundary b R B m onLayer (Cut.addField y z t))).toMeasure =
      LatticeGibbs.Quartic.gibbsMeasure (Cut.freeBonds n B)
        (Affine.move h (direction R B z) t) r l := by
    unfold h
    rw [← source_add p b fit sub onLayer y z t]
    rfl
  simp_rw [pinPrediction, he]
  exact hd

end Response

section Sensitivity
open FixedPinsResponse (cost pinCost windowCost)

theorem direction_sum (R : ℕ) (fit : TorusChart.Fits n s B) (hB : FreeCore B m)
    (z : Fixed m) : (∑ u : ↥B, direction R B z u) ≤ 6 * mesh n := by
  refine le_trans ?_ (free_degree z)
  refine le_trans ?_ (sum_le (includeFree hB) (include_injective fit hB)
    (fun u => interaction n adj u.val z.val) (fun _ => Cut.bonds_nonneg n _ _))
  exact Finset.sum_le_sum fun u _ => (direction_le R B z u).2

variable (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (b : Bool)
    (fit : TorusChart.Fits n s (cube n R)) (sub : B ⊆ cube n R)
    (hB : FreeCore B m) (onLayer : PinsOn R B m) (geom : Surface.Layer m ρ c D)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (hb : ∀ X, |signed b F X| ≤ M)
    (hF : CoordLip (fun φ => signed b F (boxField n B φ)) (fun _ => C * mesh n ^ 3))

include spin pair add fit sub hB geom hC hU collar hb hF

omit hU in
theorem cov_bound (y : Fixed m → ℝ) (u : ↥B) :
    let μ := (pinned p n B (boundary b R B m onLayer y)).toMeasure
    |cov μ (fun φ => φ u) (fun φ => signed b F (boxField n B φ))| ≤
      C * (U * ρ (includeFree hB u).val) := by
  have hw : CoordLip (fun φ => signed b F (boxField n B φ))
      (fun i => C * Surface.weight ρ (includeFree hB i).val) := by
    intro x i t
    exact (hF x i t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Surface.weight_one (includeFree hB i).val (geom.positive _) (geom.upper _)) hC)
      (abs_nonneg t))
  have h := cov_le_zero (Cut.freeBonds n B)
    (PinOrder.source p n B (boundary b R B m onLayer y)) spin p n
    (fun x z => Cut.bonds_symm n x.val z.val) (fun x z => Cut.bonds_nonneg n x.val z.val)
    hF.continuous.measurable (fun φ => hb (boxField n B φ)) hw u
  refine h.trans ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (core_collar pair add p (core_fit fit sub) hB geom collar u) hC

theorem partial_bound (hf : Measurable (signed b F)) (y : Fixed m → ℝ) (z : Fixed m) :
    ∃ d, HasDerivAt (fun t => pinPrediction p b R B m F onLayer (Cut.addField y z t)) d 0 ∧
      |d| ≤ pinCost (cube n R) m (cost C U c) z := by
  refine ⟨_, derivative p b fit sub onLayer hf hb y z, ?_⟩
  by_cases hz : Critical.coord z.val ∈ cube n R
  · rw [pinCost, ite_eq_left hz]
    have ha := mesh_pos n
    have hc := geom.pos
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u : ↥B, direction R B z u * (C * (U * (4 * mesh n))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (direction_le R B z u).1]
        by_cases he : adj (includeFree hB u).val z.val
        · have hedge := geom.edge _ _ (includeFree hB u).property z.property he
          exact mul_le_mul_of_nonneg_left ((cov_bound spin pair add p b fit sub hB onLayer
            geom hC collar hb hF y u).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hedge hU) hC)) (direction_le R B z u).1
        have hn : direction R B z u = 0 := by
          apply le_antisymm _ (direction_le R B z u).1
          refine (direction_le R B z u).2.trans_eq ?_
          exact ite_eq_right he
        simp [hn]
      _ ≤ (6 * mesh n) * (C * (U * (4 * mesh n))) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (direction_sum R (core_fit fit sub) hB z) (by positivity)
      _ = cost C U c * (c * mesh n ^ 2) := by unfold cost; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom.lower _ z.property) (by unfold cost; positivity)
  simp [pinCost, direction, hz]

theorem localized (hf : Measurable (signed b F)) :
    CoordLip (pinPrediction p b R B m F onLayer) (pinCost (cube n R) m (cost C U c)) :=
  CoordLip.of_zero_with inferInstance
    (partial_bound spin pair add p b fit sub hB onLayer geom hC hU collar hb hF hf)

end Sensitivity

section Signed
open BoundaryCost
open scoped ContDiff

theorem signed_meas (b : Bool) (hf : IncreasingCylinder F) : Measurable (signed b F) := by
  cases b
  · exact (PinOrder.meas hf).neg
  exact PinOrder.meas hf

/-- One constant works for both signs, every mesh and every core.
Tests on sites omitted from the core are simply integrated against zero
by the definition of boxField. -/
theorem signed_smear {d : ℕ} (f : Fin d → Test) (g : (Fin d → ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ g) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (n : ℕ) (B : Finset Site),
      CoordLip (fun φ => signed b (fun X => g (fun i => X (f i))) (boxField n B φ))
        (fun _ => C * mesh n ^ 3) := by
  obtain ⟨T, ht, hT⟩ := FixedPinsResponse.tests_bound f
  have hl := (norm_nonneg _).trans (hL 0)
  refine ⟨L*T, mul_nonneg hl ht, ?_⟩
  intro b n B
  let w (a : Fin d) (i : ↥B) := mesh n ^ 3 * f a (point n i.val)
  have hw (a i) : |w a i| ≤ T * mesh n ^ 3 := by
    unfold w
    rw [abs_mul, abs_of_pos (pow_pos (mesh_pos n) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hT _ _) (pow_pos (mesh_pos n) 3).le
  have he (φ) : smear w φ = fun a => boxField n B φ (f a) := by
    ext a
    rw [smear, boxField, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have h := PinGradient.cylinder_lip hg hL
    (a := fun _ => T * mesh n ^ 3) (fun _ => mul_nonneg ht (pow_pos (mesh_pos n) 3).le) hw
  simp_rw [he, ← mul_assoc] at h
  cases b
  · intro x i t
    simpa only [signed, Bool.false_eq_true, ite_false, Pi.neg_apply, neg_sub_neg,
      abs_sub_comm] using h x i t
  exact h

theorem signed_coordinates (hf : IncreasingCylinder F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (n : ℕ) (B : Finset Site),
      CoordLip (fun φ => signed b F (boxField n B φ)) (fun _ => C * mesh n ^ 3) := by
  obtain ⟨d, f, g, _, _, hg, ⟨L, hL⟩, rfl⟩ := hf
  exact signed_smear f g hg (fun x => (hL x).2)

theorem boundary_mono (b : Bool) (onLayer : PinsOn R B m) :
    Monotone (boundary b R B m onLayer) := by
  intro y y' h j
  unfold boundary
  split
  · exact h _
  exact le_rfl

/-- The plus prediction is increasing in the free pin data. The signed
minus prediction is decreasing, since the observable has been negated. -/
theorem pin_order (p : Parameters) (b : Bool) (onLayer : PinsOn R B m)
    (hf : IncreasingCylinder F) :
    if b then Monotone (pinPrediction p b R B m F onLayer)
    else Antitone (pinPrediction p b R B m F onLayer) := by
  have hm := (PinOrder.meas hf).comp (measurable_boxField n B)
  obtain ⟨A, _, hA⟩ := hf.bound
  have hi (ξ : Pins B) : Integrable (F ∘ boxField n B) (pinned p n B ξ).toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable A (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]; exact hA _)
  have hu (a : Bool) {y y' : Fixed m → ℝ} (hy : y ≤ y') :=
    (PinOrder.increasing p n B (boundary_mono a onLayer hy)).monotone hm
      (PinOrder.box_monotone n B hf) (hi _) (hi _)
  cases b
  · change Antitone _
    intro y y' hy
    simp only [pinPrediction, signed, Bool.false_eq_true, ite_false, Pi.neg_apply, integral_neg,
      neg_le_neg_iff]
    exact hu false hy
  · change Monotone _
    exact fun _ _ hy => hu true hy

theorem ramp_unit {d : ℕ} (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ) (X : Field) :
    |Ramp.cylinder f a k X| ≤ 1 := by
  have h := Ramp.bounds a k Finset.univ (fun i => X (f i))
  exact (abs_of_nonneg h.1).le.trans h.2

end Signed

section RampBridge
open FixedPinsResponse (pinCost cost)

/-- Signed ramp specialization. The Lipschitz constant is fixed before
the mesh, the core, the masses, and every choice of pin values. -/
theorem ramp_bridge {d : ℕ} (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (b : Bool) (R s : ℕ) (c D U : ℝ)
    (hc : 0 < c) (hU : 0 ≤ U) (f : Fin d → Test) (a : Fin d → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (B : Finset Site) (m ρ : Torus n s → ℝ),
      FreeCore B m → PinsOn R B m → B ⊆ cube n R → TorusChart.Fits n s (cube n R) →
      Surface.Layer m ρ c D →
      (∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u) →
      ∃ G : (Fixed m → ℝ) → ℝ, (∀ y, |G y| ≤ 1) ∧
        CoordLip G (pinCost (cube n R) m C) ∧
        ∀ φ, predict p b n R B (Ramp.cylinder f a k) (torusField n s φ) =
          G (fun z => φ z.val) := by
  obtain ⟨L, hL⟩ := Ramp.lipschitz a k Finset.univ
  obtain ⟨K, hK, hcoord⟩ := signed_smear f (Ramp.product a k Finset.univ)
    (Ramp.smooth a k Finset.univ) (L := (L : ℝ))
    (fun _ => norm_fderiv_le_of_lipschitz ℝ hL)
  let F := Ramp.cylinder f a k
  have hm : Measurable F := (Ramp.smooth a k Finset.univ).continuous.measurable.comp
    (Measurable.of_eval fun i => measurable_pi_apply (f i))
  have hsm : Measurable (signed b F) := by cases b; exact hm.neg; exact hm
  have hb (X) : |signed b F X| ≤ 1 := by
    cases b <;> simpa only [signed, Bool.false_eq_true, ite_false, ite_true,
      Pi.neg_apply, abs_neg] using ramp_unit f a k X
  refine ⟨cost K U c, by unfold cost; positivity, ?_⟩
  intro n B m ρ hB onLayer sub fit geom collar
  exact ⟨pinPrediction p b R B m F onLayer, pinPrediction_bound p b onLayer (ramp_unit f a k),
    localized spin pair add p b fit sub hB onLayer geom hK hU collar hb (hcoord b n B) hsm,
    predict_torus p b onLayer F⟩

end RampBridge

end QuarticField.CoreSensitivity
end
