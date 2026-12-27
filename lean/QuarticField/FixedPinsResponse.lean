-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinGradient
public import QuarticField.CubePair
public import QuarticField.PinOrder
public import QuarticField.TorusChart
public import QuarticField.GridTrace
public import QuarticField.GridLayer
public import QuarticField.PinInterval

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.FixedPinsResponse
open Split PinGradient

variable {n s R : ℕ} {B : Finset Site} {m ρ : Torus n s → ℝ} {c D C U M : ℝ}

/-- Exactly the cube sites off the completed layer are integrated out. -/
def free (B : Finset Site) (m : Torus n s → ℝ) (i : ↥B) :=
  m (Critical.wrap n s i.val) = 0

abbrev Interior (B : Finset Site) (m : Torus n s → ℝ) := In (free B m)
abbrev Observed (B : Finset Site) (m : Torus n s → ℝ) := Out (free B m)

def freeSite (i : Interior B m) : Free m := ⟨Critical.wrap n s i.val.val, i.property⟩
def pinSite (i : Observed B m) : Fixed m := ⟨Critical.wrap n s i.val.val, i.property⟩

theorem free_inj (fit : TorusChart.Fits n s B) :
    Function.Injective (freeSite (B := B) (m := m)) := by
  intro i j he
  exact Subtype.ext (Subtype.ext ((fit.free i.val).symm.trans
    ((congrArg (fun x : Free m => Critical.coord x.val) he).trans (fit.free j.val))))

theorem pin_inj (fit : TorusChart.Fits n s B) :
    Function.Injective (pinSite (B := B) (m := m)) := by
  intro i j he
  exact Subtype.ext (Subtype.ext ((fit.free i.val).symm.trans
    ((congrArg (fun x : Fixed m => Critical.coord x.val) he).trans (fit.free j.val))))

theorem box_bonds (fit : TorusChart.Fits n s B) (i j : ↥B) :
    Cut.freeBonds n B i j = interaction n adj (Critical.wrap n s i.val) (Critical.wrap n s j.val) := by
  rw [TorusChart.bond i _ fit, fit.free j]
  rfl

/-- The zero-field reference after fixing the interior pins to zero has
all its sites and interactions inside the full zero-pin reference. -/
theorem pair_le (add : Inputs.AddBonds) (p : Parameters) (fit : TorusChart.Fits n s B)
    (i u : Interior B m) :
    Surface.pair (Jl (free B m) (Cut.freeBonds n B)) (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) i u ≤
    Surface.pair (Jl (fun x => m x = 0) (interaction n adj)) (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) (freeSite i) (freeSite u) := by
  exact add (Interior B m) (Free m) freeSite (Jl (free B m) (Cut.freeBonds n B))
    (Jl (fun x => m x = 0) (interaction n adj)) (fun _ => diagonal p n)
    (p.coupling * mesh n ^ 3) (free_inj fit) (mul_pos p.positive (pow_pos (mesh_pos n) _))
    (fun x y => Cut.bonds_symm n x.val.val y.val.val)
    (fun x y => Cut.bonds_symm n x.val y.val)
    (fun x y => Cut.bonds_nonneg n x.val.val y.val.val)
    (fun x y => Cut.bonds_nonneg n x.val y.val)
    (fun x y => (box_bonds fit x.val y.val).le) i u

private theorem sum_injection {I V : Type} [Fintype I] [Fintype V] (f : I → V)
    (hi : Function.Injective f) (g : V → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i, g (f i) ≤ ∑ j, g j := by
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg j)

/-- The same collar constant works up to the edge of the box. -/
theorem box_collar (pair : Inputs.PairInequalities) (add : Inputs.AddBonds)
    (p : Parameters) (fit : TorusChart.Fits n s B) (geom : Surface.Layer m ρ c D)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (u : Interior B m) :
    (∑ i : Interior B m, Surface.weight ρ (freeSite i).val *
      Surface.pair (Jl (free B m) (Cut.freeBonds n B)) (fun _ => diagonal p n)
        (p.coupling * mesh n ^ 3) i u) ≤ U * ρ (freeSite u).val := by
  let H := Surface.pair (Jl (fun x => m x = 0) (interaction n adj))
    (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
  have hw (i) : 0 ≤ Surface.weight ρ i :=
    (pow_pos (mesh_pos n) 3).le.trans (Surface.weight_one i (geom.positive i) (geom.upper i))
  have hn (i : Free m) : 0 ≤ H i (freeSite u) :=
    pair.positive (Free m) (Jl (fun x => m x = 0) (interaction n adj))
      (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
      (fun x y => Cut.bonds_symm n x.val y.val) (fun x y => Cut.bonds_nonneg n x.val y.val)
      (mul_pos p.positive (pow_pos (mesh_pos n) _)) i (freeSite u)
  refine le_trans ?_ (PinGradient.free_collar p collar (freeSite u))
  refine le_trans ?_ (sum_injection freeSite (free_inj (m := m) fit)
    (fun i => Surface.weight ρ i.val * H i (freeSite u)) (fun i => mul_nonneg (hw _) (hn i)))
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pair_le add p fit i u) (hw _)

theorem box_degree (fit : TorusChart.Fits n s B) (z : Observed B m) :
    (∑ u : Interior B m, Cut.freeBonds n B u.val z.val) ≤ 6 * mesh n := by
  refine le_trans ?_ (free_degree (pinSite z))
  refine le_trans (le_of_eq ?_) (sum_injection freeSite (free_inj (m := m) fit)
    (fun u => interaction n adj u.val (pinSite z).val) (fun _ => Cut.bonds_nonneg n _ _))
  exact Finset.sum_congr rfl fun u _ => box_bonds fit _ _

section Conditional

/-- Pin values inside the box are read from the completed layer. -/
def restrictPins (B : Finset Site) (m : Torus n s → ℝ) (y : Fixed m → ℝ)
    (i : Observed B m) := y (pinSite i)

/-- A box configuration determines those pins, with arbitrary zero
padding on the rest of the completed surface. -/
def readPins (B : Finset Site) (m : Torus n s → ℝ) (φ : ↥B → ℝ) (z : Fixed m) :=
  if h : Critical.coord z.val ∈ B then φ ⟨Critical.coord z.val, h⟩ else 0

theorem restrict_read (fit : TorusChart.Fits n s B) (φ : ↥B → ℝ) :
    restrictPins B m (readPins B m φ) = right (free B m) φ := by
  ext i
  have hi : Critical.coord (pinSite i).val = i.val.val := fit.free i.val
  have hin : Critical.coord (pinSite i).val ∈ B := hi.symm ▸ i.val.property
  rw [restrictPins, readPins, dite_eq_left hin]
  exact congrArg φ (Subtype.ext hi)

/-- Everywhere-defined conditional mean under the actual uncut Gibbs
law with exterior configuration η and prescribed interior pins z. -/
def boxMean (p : Parameters) (B : Finset Site) (m : Torus n s → ℝ) (η : Pins B)
    (G : (Interior B m → ℝ) → ℝ) (z : Observed B m → ℝ) :=
  prediction (Cut.freeBonds n B) (PinOrder.source p n B η) (free B m) p n G z

def predict (p : Parameters) (B : Finset Site) (m : Torus n s → ℝ) (η : Pins B)
    (G : (Interior B m → ℝ) → ℝ) (y : Fixed m → ℝ) :=
  boxMean p B m η G (restrictPins B m y)

variable (p : Parameters) (η : Pins B) {G : (Interior B m → ℝ) → ℝ}

theorem ignores {y y' : Fixed m → ℝ}
    (he : ∀ i : Fixed m, Critical.coord i.val ∈ B → y i = y' i) (fit : TorusChart.Fits n s B) :
    predict p B m η G y = predict p B m η G y' := by
  apply congrArg (boxMean p B m η G)
  ext i
  apply he (pinSite i)
  change Critical.coord (Critical.wrap n s i.val.val) ∈ B
  rw [fit.free i.val]
  exact i.val.property

theorem predict_bounded (hb : ∀ φ, |G φ| ≤ M) (y : Fixed m → ℝ) :
    |predict p B m η G y| ≤ M := by
  rw [predict, boxMean, prediction_kernel]
  exact kernel_bound _ _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (fun φ => hb (left (free B m) φ)) _

theorem predict_measurable (hg : Measurable G) : Measurable (predict p B m η G) := by
  have hr : Measurable (restrictPins B m) :=
    Measurable.of_eval fun i => measurable_pi_apply (pinSite i)
  have he := funext (prediction_kernel (Cut.freeBonds n B) (PinOrder.source p n B η)
    (free B m) p n G)
  have hbox : Measurable (boxMean p B m η G) := by
    unfold boxMean
    rw [he]
    exact kernel_measurable _ _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
      (hg.comp (left_measurable _))
  exact hbox.comp hr

/-- The predictor gives the conditional expectation against every
bounded measurable test of the extra pins, under the uncut box law. -/
theorem tested (fit : TorusChart.Fits n s B) (hg : Measurable G) (hb : ∀ φ, |G φ| ≤ M)
    {H : (Observed B m → ℝ) → ℝ} {K : ℝ} (hh : Measurable H) (hk : ∀ z, |H z| ≤ K) :
    let A := free B m
    let μ := (pinned p n B η).toMeasure
    (∫ φ, G (left A φ) * H (right A φ) ∂μ) =
      ∫ φ, predict p B m η G (readPins B m φ) * H (right A φ) ∂μ := by
  have ht := block_conditional (free B m) (Cut.freeBonds n B) (PinOrder.source p n B η)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    (fun i j => Cut.bonds_symm n i.val j.val) (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _))
    (F := fun φ => G (left (free B m) φ)) (hg.comp (left_measurable _))
    (fun φ => hb (left (free B m) φ)) hh hk
  dsimp only
  simp_rw [predict, restrict_read fit, boxMean, prediction_kernel]
  exact ht

theorem increasing (hg : Measurable G) (hb : ∀ φ, |G φ| ≤ M) (hmono : Monotone G) :
    Monotone (predict p B m η G) := by
  intro y y' hy
  let A := free B m
  let J := Cut.freeBonds n B
  let h := PinOrder.source p n B η
  let r := fun _ : ↥B => diagonal p n
  let l := fun _ : ↥B => p.coupling * mesh n ^ 3
  let μ := fun z => Split.law A J h r l (restrictPins B m z)
  have hl (i) : 0 < l i := mul_pos p.positive (pow_pos (mesh_pos n) _)
  have hp (z) : IsProbabilityMeasure (μ z) := law_prob A J h r l hl _
  have hi (z) : Integrable G (μ z) := by
    have := hp z
    exact Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb _)
  have hsrc : Split.source A J h (restrictPins B m y) ≤ Split.source A J h (restrictPins B m y') :=
    fun i => add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hy (pinSite j)) (Cut.bonds_nonneg n i.val.val j.val.val))
  have hass : Association.Related (μ y) (μ y') :=
    Association.uncut (J := Jl A J) (fun i j => Cut.bonds_nonneg n i.val.val j.val.val)
      (fun i => hl i.val) hsrc
  have hpy := hp y
  have hpy' := hp y'
  exact hass.monotone hg hmono (hi y) (hi y')

end Conditional

section Sensitivity

def cost (C U c : ℝ) := 24 * C * U / c

/-- The discrete derivative weight is zero on the part of the completed
layer beyond the box. -/
def pinCost (B : Finset Site) (m : Torus n s → ℝ) (K : ℝ) (z : Fixed m) :=
  if Critical.coord z.val ∈ B then K * m z.val else 0

variable (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (η : Pins B)
    (fit : TorusChart.Fits n s B) (geom : Surface.Layer m ρ c D) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    {G : (Interior B m → ℝ) → ℝ} (hb : ∀ x, |G x| ≤ M)
    (hG : CoordLip G (fun _ => C * mesh n ^ 3))

include spin pair add fit geom hC hU collar hb hG

/-- The fixed exterior modifies only the linear source. DSS removes
this source as well as the one induced by the prescribed layer pins. -/
theorem box_deriv (z : Observed B m → ℝ) (t : Observed B m) :
    ∃ d, HasDerivAt (fun u => boxMean p B m η G (Cut.addField z t u)) d 0 ∧
      |d| ≤ cost C U c * m (pinSite t).val := by
  have hw : CoordLip G (fun i => C * Surface.weight ρ (freeSite i).val) := by
    intro x i u
    exact (hG x i u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Surface.weight_one (freeSite i).val (geom.positive _) (geom.upper _)) hC)
        (abs_nonneg _))
  obtain ⟨d, hd, hbound⟩ := pin_bound (Cut.freeBonds n B) (PinOrder.source p n B η)
    (free B m) spin p n (fun i j => Cut.bonds_symm n i.val j.val)
    (fun i j => Cut.bonds_nonneg n i.val j.val) hG.continuous.measurable hb hw z t
  have ha := mesh_pos n
  have hc := geom.pos
  refine ⟨d, hd, hbound.trans ?_⟩
  calc
    _ ≤ ∑ u : Interior B m, Cut.freeBonds n B u.val t.val * (C * (U * (4 * mesh n))) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases he : adj u.val.val t.val.val
      · refine mul_le_mul_of_nonneg_left ?_ (Cut.bonds_nonneg n u.val.val t.val.val)
        simp only [mul_assoc, ← Finset.mul_sum]
        have hedge := geom.edge (freeSite u).val (pinSite t).val u.property t.property
          (TorusChart.edge he)
        exact mul_le_mul_of_nonneg_left ((box_collar pair add p fit geom collar u).trans
          (mul_le_mul_of_nonneg_left hedge hU)) hC
      · simp [Cut.freeBonds, interaction, he]
    _ ≤ (6 * mesh n) * (C * (U * (4 * mesh n))) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (box_degree fit t) (by positivity)
    _ = cost C U c * (c * mesh n ^ 2) := by unfold cost; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom.lower _ (pinSite t).property)
      (by unfold cost; positivity)

/-- Differentiate in the coordinates of the full layer. Exterior pins
on that layer have exactly zero derivative. -/
theorem predict_deriv (y : Fixed m → ℝ) (z : Fixed m) :
    ∃ d, HasDerivAt (fun u => predict p B m η G (Cut.addField y z u)) d 0 ∧
      |d| ≤ pinCost B m (cost C U c) z := by
  by_cases hz : Critical.coord z.val ∈ B
  · let t : Observed B m := ⟨⟨Critical.coord z.val, hz⟩, by
      change ¬m (Critical.wrap n s (Critical.coord z.val)) = 0
      rw [Critical.wrap_coord]; exact z.property⟩
    have ht : pinSite t = z := Subtype.ext (Critical.wrap_coord _)
    have he (u : ℝ) :
        restrictPins B m (Cut.addField y z u) = Cut.addField (restrictPins B m y) t u := by
      ext i
      have hiff : pinSite i = z ↔ i = t := by rw [← ht, (pin_inj (m := m) fit).eq_iff]
      simp only [restrictPins, Cut.addField, hiff]
    obtain ⟨d,hd,hu⟩ := box_deriv spin pair add p η fit geom hC hU collar hb hG
      (restrictPins B m y) t
    rw [ht] at hu
    simp only [predict, he, pinCost, hz, ite_true]
    exact ⟨d,hd,hu⟩
  · have he (u : ℝ) : predict p B m η G (Cut.addField y z u) = predict p B m η G y := by
      refine ignores p η ?_ fit
      intro i hi
      have hn : i ≠ z := by intro e; subst i; exact hz hi
      simp [Cut.addField, hn]
    simp only [he, pinCost, hz, ite_false]
    exact ⟨0, hasDerivAt_const _ _, by simp⟩

theorem predict_lip :
    CoordLip (predict p B m η G) (pinCost B m (cost C U c)) :=
  CoordLip.of_zero_with inferInstance
    (predict_deriv spin pair add p η fit geom hC hU collar hb hG)

end Sensitivity

section Cylinders
open BoundaryCost
open scoped ContDiff
variable {d : ℕ} {g : (Fin d → ℝ) → ℝ} {f : Fin d → Test} {L T : ℝ}

/-- Sample the tests only on the free spins of the cube. -/
def weights (B : Finset Site) (m : Torus n s → ℝ) (f : Fin d → Test)
    (a : Fin d) (i : Interior B m) := mesh n ^ 3 * f a (point n i.val.val)

def cylinder (B : Finset Site) (m : Torus n s → ℝ) (f : Fin d → Test)
    (g : (Fin d → ℝ) → ℝ) (φ : Interior B m → ℝ) := g (smear (weights B m f) φ)

theorem tests_bound (f : Fin d → Test) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ i x, |f i x| ≤ T := by
  choose b hb using fun i => (f i).hasCompactSupport.exists_bound_of_continuous (f i).continuous
  have hn (i) (_ : i ∈ Finset.univ) := (norm_nonneg _).trans (hb i 0)
  refine ⟨∑ i, b i, Finset.sum_nonneg hn, fun i x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hb i x).trans (Finset.single_le_sum hn (Finset.mem_univ i))

theorem cylinder_coord (B : Finset Site) (m : Torus n s → ℝ)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    (ht : 0 ≤ T) (hf : ∀ i x, |f i x| ≤ T) :
    CoordLip (cylinder B m f g) (fun _ => L * T * mesh n ^ 3) := by
  have hw (a : Fin d) (i : Interior B m) : |weights B m f a i| ≤ T * mesh n ^ 3 := by
    rw [weights, abs_mul, abs_of_pos (pow_pos (mesh_pos n) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _ _) (pow_pos (mesh_pos n) 3).le
  change CoordLip (fun φ => g (smear (weights B m f) φ)) _
  simpa only [mul_assoc] using PinGradient.cylinder_lip hg hl
    (a := fun _ => T * mesh n ^ 3) (fun _ => mul_nonneg ht (pow_pos (mesh_pos n) 3).le) hw

theorem cylinder_increasing (B : Finset Site) (m : Torus n s → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hg : Monotone g) : Monotone (cylinder B m f g) :=
  hg.comp (monotone_smear (w := weights B m f)
    (fun _ _ => mul_nonneg (pow_pos (mesh_pos n) 3).le (hf _ _)))

/-- The free-spin cylinder is precisely the original observable when
the tests vanish on the internal pins. -/
theorem cylinder_eq (vanish : ∀ a (z : Observed B m), f a (point n z.val.val) = 0)
    (g : (Fin d → ℝ) → ℝ) (φ : ↥B → ℝ) :
    cylinder B m f g (left (free B m) φ) = g (fun a => boxField n B φ (f a)) := by
  apply congrArg g
  ext a
  rw [boxField, ← Fintype.sum_subtype_add_sum_subtype (free B m)
    (fun i : ↥B => f a (point n i.val) * φ i),
    Finset.sum_eq_zero (s := Finset.univ (α := Observed B m))
      (fun i _ => by rw [vanish a i, zero_mul]), add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- Both signs of the exterior boundary use the uncut pinned box. -/
def cubePredict (p : Parameters) (R : ℕ) (plus : Bool) (m : Torus n s → ℝ)
    (f : Fin d → Test) (g : (Fin d → ℝ) → ℝ) :=
  predict p (cube n R) m (fixedPins n R plus) (cylinder (cube n R) m f g)

theorem cube_lip (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (plus : Bool)
    (hR : 0 < R) (hs : 8 * R ≤ side s)
    (geom : Surface.Layer m ρ c D) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p m x u) ≤ U * ρ u)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ M) (hl : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    (ht : 0 ≤ T) (hf : ∀ i x, |f i x| ≤ T) :
    CoordLip (cubePredict p R plus m f g) (pinCost (cube n R) m (cost (L*T) U c)) :=
  predict_lip spin pair add p (fixedPins n R plus) (PinInterval.fits n hR hs) geom
    (mul_nonneg ((norm_nonneg _).trans (hl 0)) ht) hU collar
    (fun φ => hb (smear (weights (cube n R) m f) φ)) (cylinder_coord _ m hg hl ht hf)

theorem cube_tested (p : Parameters) (plus : Bool) (hR : 0 < R) (hs : 8 * R ≤ side s)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ M)
    (vanish : ∀ a (z : Observed (cube n R) m), f a (point n z.val.val) = 0)
    {H : (Observed (cube n R) m → ℝ) → ℝ} {K : ℝ} (hh : Measurable H) (hk : ∀ z, |H z| ≤ K) :
    let B := cube n R
    let A := free B m
    let μ := (pinned p n B (fixedPins n R plus)).toMeasure
    (∫ φ, g (fun a => boxField n B φ (f a)) * H (right A φ) ∂μ) =
      ∫ φ, cubePredict p R plus m f g (readPins B m φ) * H (right A φ) ∂μ := by
  have hm : Measurable (smear (weights (cube n R) m f)) := by unfold smear; fun_prop
  have h := tested p (fixedPins n R plus) (G := cylinder (cube n R) m f g)
    (PinInterval.fits n hR hs) (hg.continuous.measurable.comp hm)
    (fun φ => hb (smear (weights (cube n R) m f) φ)) hh hk
  dsimp only at h
  simp_rw [cylinder_eq vanish g] at h
  exact h

end Cylinders

section Grid
open GridSurface
open scoped ContDiff
variable {S : Set Space} {d : ℕ} {f : Fin d → Test} {g : (Fin d → ℝ) → ℝ}
    {δ L T : ℝ}

/-- A compact part of the completed surface. δ may be any positive
buffer within the patch where the completion agrees with the original. -/
def window (S : Set Space) (R : ℕ) (δ : ℝ) := S ∩ Metric.closedBall (0 : Space) ((R : ℝ) + δ)

theorem compact_window (hS : IsCompact S) (R : ℕ) (δ : ℝ) : IsCompact (window S R δ) :=
  hS.inter_right Metric.isClosed_closedBall

theorem pin_active {z : Torus n s} (hz : masses S s n z ≠ 0) : z ∈ active n s S := by
  by_contra hn
  exact hz (masses_inactive hn)

theorem projected_inside (hS : IsCompact S) (hR : 0 < R) (ha : 2 * mesh n ≤ δ)
    (z : Fixed (masses S s n)) (hz : Critical.coord z.val ∈ cube n R) :
    projection n s hS z.val ∈ window S R δ := by
  obtain ⟨hs, hd⟩ := projection_spec hS (pin_active z.property)
  have hpos : ‖Infrared.position n s z.val‖ < (R : ℝ) := (mem_cube hR _).mp hz
  refine ⟨hs, Metric.mem_closedBall.mpr ?_⟩
  refine (dist_triangle _ (Infrared.position n s z.val) _).trans ?_
  rw [dist_comm, dist_zero_right, add_comm]
  exact add_le_add hpos.le (hd.trans ha)

/-- For fixed tests disjoint from S, all their lattice versions ignore
the additional pins for sufficiently small mesh. -/
theorem eventually_vanish (hS : IsCompact S) (hR : 0 < R) (hs : 8 * R ≤ side s)
    (away : ∀ a, Disjoint (tsupport (f a)) S) :
    ∀ᶠ n in atTop, ∀ a (z : Observed (cube n R) (masses S s n)),
      f a (point n z.val.val) = 0 := by
  have hsub (a) : S ⊆ (tsupport (f a))ᶜ :=
    fun _ hx hf => Set.disjoint_left.mp (away a) hf hx
  filter_upwards [eventually_all.mpr (fun a =>
    eventually_active_subset s hS (isClosed_tsupport (f a)).isOpen_compl (hsub a))] with n hn
  intro a z
  have hz := hn a (pinSite z).val (pin_active (pinSite z).property)
  change point n (Critical.coord (Critical.wrap n s z.val.val)) ∉ tsupport (f a) at hz
  rw [(PinInterval.fits n hR hs).free z.val] at hz
  exact image_eq_zero_of_notMem_tsupport hz

def windowCost (hS : IsCompact S) (R : ℕ) (δ K : ℝ) (z : Fixed (masses S s n)) :=
  if projection n s hS z.val ∈ window S R δ then K * masses S s n z.val else 0

theorem localize (hS : IsCompact S) (hR : 0 < R) (ha : 2 * mesh n ≤ δ)
    {K : ℝ} (hK : 0 ≤ K) {P : (Fixed (masses S s n) → ℝ) → ℝ}
    (hp : CoordLip P (pinCost (cube n R) (masses S s n) K)) :
    CoordLip P (windowCost hS R δ K) := by
  intro x z t
  refine (hp x z t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
  unfold pinCost windowCost
  by_cases hz : Critical.coord z.val ∈ cube n R
  · rw [ite_eq_left hz, ite_eq_left (projected_inside hS hR ha z hz)]
  rw [ite_eq_right hz]
  split
  · exact mul_nonneg hK (masses_nonneg _ _ _ _)
  exact le_rfl

/-- Fixed mesh version of the derivative hypothesis of the patch lemma
for the completed layer, with the paper's two choices of boundary sign. -/
theorem grid_lip (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (plus : Bool)
    (hR : 0 < R) (hs : 8 * R ≤ side s) (hS : IsCompact S) (ha : 2 * mesh n ≤ δ)
    (geom : Surface.Layer (masses S s n) ρ c D) (hU : 0 ≤ U)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * Surface.dirichlet p (masses S s n) x u) ≤ U * ρ u)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ M) (hl : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    (ht : 0 ≤ T) (hf : ∀ i x, |f i x| ≤ T) :
    CoordLip (cubePredict p R plus (masses S s n) f g) (windowCost hS R δ (cost (L*T) U c)) := by
  have hc := geom.pos
  have hL := (norm_nonneg _).trans (hl 0)
  exact localize hS hR ha (by unfold cost; positivity)
    (cube_lip spin pair add p plus hR hs geom hU collar hg hb hl ht hf)

end Grid

section ConditionalMean
open ProbabilityTheory BoundaryCost
open scoped ContDiff
variable {d : ℕ} {f : Fin d → Test} {g : (Fin d → ℝ) → ℝ}

/-- Fill the unobserved part of the completed layer by zeros. On the
interior part this is the inverse relabeling of the pin variables. -/
def pad (B : Finset Site) (m : Torus n s → ℝ) (z : Observed B m → ℝ) (i : Fixed m) :=
  if h : Critical.coord i.val ∈ B then
    z ⟨⟨Critical.coord i.val,h⟩, by
      change ¬m (Critical.wrap n s (Critical.coord i.val)) = 0
      rw [Critical.wrap_coord]; exact i.property⟩
  else 0

theorem pad_measurable (B : Finset Site) (m : Torus n s → ℝ) :
    Measurable (pad B m) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : Critical.coord i.val ∈ B
  · simp only [pad, dite_eq_left hi]; exact measurable_pi_apply _
  · simp only [pad, dite_eq_right hi]; exact measurable_const

theorem pad_right (B : Finset Site) (m : Torus n s → ℝ) (φ : ↥B → ℝ) :
    pad B m (right (free B m) φ) = readPins B m φ := by
  ext z
  unfold pad readPins
  split <;> rfl

theorem readPins_measurable (B : Finset Site) (m : Torus n s → ℝ) :
    Measurable (readPins B m) := by
  rw [← funext (pad_right B m)]
  exact (pad_measurable B m).comp (right_measurable _)

private theorem conditional_of_tests {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} {Z : X → Y} {P : Y → ℝ}
    (hi : Integrable F μ) (hz : Measurable Z) (hp : Measurable P) (hb : ∀ z, |P z| ≤ M)
    (ht : ∀ H : Y → ℝ, Measurable H → (∀ y, |H y| ≤ 1) →
      (∫ x, F x * H (Z x) ∂μ) = ∫ x, P (Z x) * H (Z x) ∂μ) :
    (fun x => P (Z x)) =ᵐ[μ] μ[F | MeasurableSpace.comap Z inferInstance] := by
  have hj : Integrable (fun x => P (Z x)) μ :=
    Integrable.of_bound (hp.comp hz).aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb _)
  have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hz) hi
    (fun _ _ _ => hj.integrableOn) ?_ (hp.comp hm).aestronglyMeasurable
  intro s hs _
  obtain ⟨t, htm, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let H := t.indicator (fun _ => (1 : ℝ))
  have h1 : ∀ y, |H y| ≤ 1 := by
    intro y
    by_cases h : y ∈ t <;> simp [H, h]
  have he (G : X → ℝ) : (∫ x, G x * H (Z x) ∂μ) = ∫ x in Z ⁻¹' t, G x ∂μ := by
    rw [← integral_indicator (hz htm)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases h : Z x ∈ t <;> simp [H, h])
  exact (he _).symm.trans ((ht H (measurable_const.indicator htm) h1).symm.trans (he _))

/-- The everywhere-defined predictor represents the conditional mean of
the original boxField cylinder given the extra pins. Padding by zero
does not condition the outside spins in the reference torus. -/
theorem cube_condExp (p : Parameters) (plus : Bool) (hR : 0 < R) (hs : 8 * R ≤ side s)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ M)
    (vanish : ∀ a (z : Observed (cube n R) m), f a (point n z.val.val) = 0) :
    let B := cube n R
    let μ := (pinned p n B (fixedPins n R plus)).toMeasure
    (fun φ => cubePredict p R plus m f g (readPins B m φ)) =ᵐ[μ]
      μ[fun φ => g (fun a => boxField n B φ (f a)) |
        MeasurableSpace.comap (readPins B m) inferInstance] := by
  intro B μ
  have hm : Measurable (smear (weights B m f)) := by unfold smear; fun_prop
  have hf : Measurable (cylinder B m f g) := hg.continuous.measurable.comp hm
  have hpred : Measurable (cubePredict p R plus m f g) :=
    predict_measurable p (fixedPins n R plus) hf
  have hbound (y) : |cubePredict p R plus m f g y| ≤ M :=
    predict_bounded p (fixedPins n R plus) (G := cylinder B m f g)
      (fun φ => hb (smear (weights B m f) φ)) y
  have hF : Measurable (fun φ => g (fun a => boxField n B φ (f a))) := by
    refine hg.continuous.measurable.comp (Measurable.of_eval fun a => ?_)
    unfold boxField
    fun_prop
  have hi : Integrable (fun φ => g (fun a => boxField n B φ (f a))) μ :=
    Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]; exact hb _)
  refine conditional_of_tests hi (readPins_measurable B m) hpred hbound ?_
  intro H hH hK
  have h := cube_tested p plus hR hs hg hb vanish (H := H ∘ pad B m)
    (hH.comp (pad_measurable B m)) (fun z => hK (pad B m z))
  simp only [Function.comp_apply, B, pad_right] at h
  exact h

end ConditionalMean

section ActualGrid
open GridSurface
open scoped ContDiff
variable {W : Set Space} {d : ℕ} {f : Fin d → Test} {g : (Fin d → ℝ) → ℝ} {δ L : ℝ}

/-- The localization hypotheses for the actual fixed-boundary predictor.
The test vector is evaluated on the original box field, prior to any cut. -/
def GridPrediction (p : Parameters) (n s R : ℕ) (plus : Bool) (hS : IsCompact (frontier W))
    (δ M K : ℝ) (f : Fin d → Test) (g : (Fin d → ℝ) → ℝ) : Prop :=
  let B := cube n R
  let m := masses (frontier W) s n
  let P := cubePredict p R plus m f g
  let μ := (pinned p n B (fixedPins n R plus)).toMeasure
  Monotone P ∧ Measurable P ∧ (∀ y, |P y| ≤ M) ∧
    CoordLip P (windowCost hS R δ K) ∧
    (fun φ => P (readPins B m φ)) =ᵐ[μ]
      μ[fun φ => g (fun a => boxField n B φ (f a)) | MeasurableSpace.comap (readPins B m) inferInstance]

/-- The derivative cost is uniform in mesh and exterior sign. The compact
frontier is the completion and the test supports miss that frontier.
Its actual split masses and nearest projections are used throughout. -/
theorem uniform (spin : Inputs.SpinInequalities) (pair : Inputs.PairInequalities)
    (add : Inputs.AddBonds) (p : Parameters) (hW : BoundedDomain W)
    (hR : 0 < R) (hs : 8 * R ≤ side s) (hδ : 0 < δ)
    (room : frontier W ⊆ Metric.ball (0 : Space) ((side s : ℝ) / 8)) (hU : 0 ≤ U)
    (collar : ∀ᶠ n in atTop, ∀ u,
      (∑ x, Surface.weight (GridLayer.rho n s (frontier W)) x *
        Surface.dirichlet p (masses (frontier W) s n) x u) ≤ U * GridLayer.rho n s (frontier W) u)
    (hf : ∀ i x, 0 ≤ f i x) (away : ∀ a, Disjoint (tsupport (f a)) (frontier W))
    (hg : ContDiff ℝ ∞ g) (mono : Monotone g)
    (hb : ∀ x, |g x| ≤ M) (hl : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ plus : Bool,
      GridPrediction p n s R plus (frontier_compact hW) δ M K f g := by
  obtain ⟨c, D, hc, _, geom⟩ := GridLayer.layer_bounds hW
  obtain ⟨T,ht,hT⟩ := tests_bound f
  have hL := (norm_nonneg _).trans (hl 0)
  refine ⟨cost (L*T) U c, by unfold cost; positivity, ?_⟩
  filter_upwards [geom s room, collar, eventually_vanish (frontier_compact hW) hR hs away,
    Cut.mesh_small.eventually (gt_mem_nhds (half_pos hδ))] with n hgeom hcol vanish ha
  intro plus
  let m := masses (frontier W) s n
  let B := cube n R
  have hcyl := cylinder_coord B m hg hl ht hT
  have hbc (φ) : |cylinder B m f g φ| ≤ M := hb _
  have hLyr : Surface.Layer m (GridLayer.rho n s (frontier W)) c (9*D) := hgeom.1
  let hη := fixedPins n R plus
  exact ⟨increasing p hη hcyl.continuous.measurable hbc (cylinder_increasing B m hf mono),
    predict_measurable p hη hcyl.continuous.measurable, predict_bounded p hη hbc,
    grid_lip spin pair add p plus hR hs (frontier_compact hW) (by linarith) hLyr hU hcol
      hg hb hl ht hT, cube_condExp p plus hR hs hg hb vanish⟩

end ActualGrid

end QuarticField.FixedPinsResponse
end
