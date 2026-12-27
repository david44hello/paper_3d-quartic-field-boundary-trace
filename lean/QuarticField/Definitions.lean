-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Countable
public import Mathlib.Data.Pi.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Homeomorph.TransferInstance
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Uniformizable
/-! The finite-law normalization and the definitions of the main theorem statements. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace
-- Modified to share the finite law and its normalization with the three main statements.
namespace LatticeGibbs.Quartic

variable {V : Type} [Fintype V]

def sqSum (x : V → ℝ) : ℝ := ∑ i, x i ^ 2

variable (J : V → V → ℝ) (h r lam : V → ℝ)

def logWeight (x : V → ℝ) : ℝ :=
  (∑ i, (h i * x i - (r i / 2) * x i ^ 2 - lam i * x i ^ 4)) +
    (1 / 2) * ∑ i, ∑ j, J i j * x i * x j

def weight (x : V → ℝ) : ℝ := Real.exp (logWeight J h r lam x)

def partitionFn : ℝ := ∫ x, weight J h r lam x

def gibbsMean (F : (V → ℝ) → ℝ) : ℝ :=
  (∫ x, weight J h r lam x * F x) / partitionFn J h r lam

def pairMean (i j : V) : ℝ :=
  gibbsMean J h r lam (fun x => x i * x j)

theorem weight_pos (x : V → ℝ) : 0 < weight J h r lam x :=
  Real.exp_pos _

theorem continuous_logWeight : Continuous (logWeight J h r lam) := by
  unfold logWeight
  fun_prop

theorem continuous_weight : Continuous (weight J h r lam) :=
  (continuous_logWeight J h r lam).rexp

theorem quartic_bound (a l t : ℝ) (hl : 0 < l) :
    a * t ^ 2 - l * t ^ 4 ≤ a ^ 2 / (4 * l) := by
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hl)]
  linear_combination sq_nonneg (a - 2 * l * t ^ 2)

theorem interaction_le (x : V → ℝ) :
    (1 / 2) * (∑ i, ∑ j, J i j * x i * x j) ≤
      ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (J i j ^ 2 / 4 * x i ^ 2 + (1 / 4) * x j ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      linear_combination (1 / 4) * sq_nonneg (J i j * x i - x j)
    _ = ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := by
      simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm

theorem logWeight_le (hlam : ∀ i, 0 < lam i) (a : ℝ) :
    ∃ C : ℝ, ∀ x : V → ℝ, logWeight J h r lam x ≤ C - a * sqSum x := by
  let A (i : V) := 1 - r i / 2 + (∑ j, (J i j ^ 2 / 4 + 1 / 4)) + a
  refine ⟨∑ i, (h i ^ 2 / 4 + A i ^ 2 / (4 * lam i)), fun x => ?_⟩
  unfold logWeight sqSum
  refine (add_le_add le_rfl (interaction_le J x)).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := quartic_bound (A i) (lam i) (x i) (hlam i)
  simp only [A] at hi ⊢
  linear_combination hi + (1 / 4) * sq_nonneg (h i - 2 * x i)

theorem logWeight_le_const_sub_sqSum (hlam : ∀ i, 0 < lam i) :
    ∃ C : ℝ, ∀ x : V → ℝ, logWeight J h r lam x ≤ C - sqSum x := by
  simpa only [one_mul] using logWeight_le J h r lam hlam 1

theorem integral_exp_neg_sqSum_pos :
    0 < ∫ x : V → ℝ, Real.exp (-sqSum x) := by
  let f : V → ℝ → ℝ := fun _ t => Real.exp (-(1 : ℝ) * t ^ 2)
  have hp : 0 < (∫ x : V → ℝ, (∏ i, f i (x i))
      ∂(Measure.pi (fun _ : V => (volume : Measure ℝ)))) := by
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_pos fun i _ => ?_
    change 0 < ∫ t : ℝ, Real.exp (-(1 : ℝ) * t ^ 2)
    rw [integral_gaussian]
    positivity
  change 0 < (∫ x : V → ℝ, ∏ i, f i (x i)) at hp
  simpa only [f, ← Real.exp_sum, neg_one_mul, Finset.sum_neg_distrib, sqSum] using hp

theorem integrable_exp_neg_sqSum :
    Integrable (fun x : V → ℝ => Real.exp (-sqSum x)) := by
  by_contra hn
  exact (integral_exp_neg_sqSum_pos (V := V)).ne' (integral_undef hn)

theorem integrable_weight_mul_exp_sqSum (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    Integrable (fun x => weight J h r lam x * Real.exp (t * sqSum x)) := by
  obtain ⟨C, hC⟩ := logWeight_le J h r lam hlam (t + 1)
  refine ((integrable_exp_neg_sqSum (V := V)).const_mul (Real.exp C)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold weight logWeight sqSum
    fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs,
      abs_of_pos (mul_pos (weight_pos J h r lam x) (Real.exp_pos _)),
      weight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linear_combination hC x

theorem integrable_weight (hlam : ∀ i, 0 < lam i) :
    Integrable (weight J h r lam) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    integrable_weight_mul_exp_sqSum J h r lam hlam 0

theorem partitionFn_pos (hlam : ∀ i, 0 < lam i) :
    0 < partitionFn J h r lam := by
  unfold partitionFn
  refine (integral_pos_iff_support_of_nonneg
    (fun x => (weight_pos J h r lam x).le) (integrable_weight J h r lam hlam)).2 ?_
  have hs : Function.support (weight J h r lam) = Set.univ :=
    Set.eq_univ_of_forall fun x => (weight_pos J h r lam x).ne'
  rw [hs]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

theorem abs_coord_le_exp_sqSum (x : V → ℝ) (i : V) :
    |x i| ≤ Real.exp (sqSum x) := by
  calc
    |x i| ≤ x i ^ 2 + 1 := by
      apply abs_le.mpr
      constructor
      · nlinarith only [sq_nonneg (2 * x i + 1)]
      · nlinarith only [sq_nonneg (2 * x i - 1)]
    _ ≤ sqSum x + 1 := by
      refine add_le_add ?_ le_rfl
      exact Finset.single_le_sum (f := fun j => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    _ ≤ Real.exp (sqSum x) := Real.add_one_le_exp _

theorem integrable_weight_mul_exp_mul_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) (t : ℝ) :
    Integrable (fun x : V → ℝ =>
      weight J h r lam x * Real.exp (t * sqSum x) * MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C c =>
    simpa only [MvPolynomial.eval_C] using
      (integrable_weight_mul_exp_sqSum J h r lam hlam t).mul_const c
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact (hp t).add (hq t)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, ← mul_assoc]
    have hc : Continuous (fun x : V → ℝ => x i) := continuous_apply i
    refine (hp (t + 1)).mono
      ((hp t).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with x
    have hshift :
        weight J h r lam x * Real.exp ((t + 1) * sqSum x) * MvPolynomial.eval x p =
          weight J h r lam x * Real.exp (t * sqSum x) * MvPolynomial.eval x p *
            Real.exp (sqSum x) := by
      rw [add_mul, one_mul, Real.exp_add]
      ring
    rw [hshift, norm_mul _ (x i), norm_mul _ (Real.exp (sqSum x)),
      Real.norm_eq_abs (x i), Real.norm_eq_abs (Real.exp (sqSum x)),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_exp_sqSum x i) (norm_nonneg _)

theorem integrable_weight_mul_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => weight J h r lam x * MvPolynomial.eval x p) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    integrable_weight_mul_exp_mul_eval J h r lam hlam p 0

theorem integrable_weight_mul_abs_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => weight J h r lam x * |MvPolynomial.eval x p|) := by
  have hw (x : V → ℝ) : |weight J h r lam x| = weight J h r lam x :=
    abs_of_pos (weight_pos J h r lam x)
  simpa only [abs_mul, hw] using (integrable_weight_mul_eval J h r lam hlam p).abs

def density (x : V → ℝ) : ℝ :=
  (partitionFn J h r lam)⁻¹ * weight J h r lam x

def gibbsMeasure : Measure (V → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (density J h r lam x))

theorem density_pos (hlam : ∀ i, 0 < lam i) (x : V → ℝ) :
    0 < density J h r lam x :=
  mul_pos (inv_pos.mpr (partitionFn_pos J h r lam hlam)) (weight_pos J h r lam x)

theorem continuous_density : Continuous (density J h r lam) := by
  unfold density
  exact continuous_const.mul (continuous_weight J h r lam)

theorem measurable_density :
    Measurable (fun x => ENNReal.ofReal (density J h r lam x)) :=
  (continuous_density J h r lam).measurable.ennreal_ofReal

theorem toReal_density (hlam : ∀ i, 0 < lam i) (x : V → ℝ) :
    (ENNReal.ofReal (density J h r lam x)).toReal =
      (partitionFn J h r lam)⁻¹ * weight J h r lam x :=
  ENNReal.toReal_ofReal (density_pos J h r lam hlam x).le

theorem integrable_density (hlam : ∀ i, 0 < lam i) :
    Integrable (density J h r lam) :=
  (integrable_weight J h r lam hlam).const_mul (partitionFn J h r lam)⁻¹

theorem integral_density (hlam : ∀ i, 0 < lam i) :
    (∫ x, density J h r lam x) = 1 := by
  unfold density
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (partitionFn_pos J h r lam hlam).ne'

theorem isProbabilityMeasure_gibbsMeasure (hlam : ∀ i, 0 < lam i) :
    IsProbabilityMeasure (gibbsMeasure J h r lam) := by
  constructor
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density J h r lam hlam)
      (ae_of_all _ fun x => (density_pos J h r lam hlam x).le),
    integral_density J h r lam hlam, ENNReal.ofReal_one]

def gibbsLaw (hlam : ∀ i, 0 < lam i) : ProbabilityMeasure (V → ℝ) :=
  ⟨gibbsMeasure J h r lam, isProbabilityMeasure_gibbsMeasure J h r lam hlam⟩

end LatticeGibbs.Quartic
namespace QuarticField
open LatticeGibbs.Quartic
abbrev Space := Fin 3 → ℝ
abbrev Site := Fin 3 → ℤ
def mesh (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n+1)
def point (n : ℕ) (x : Site) : Space := fun i => mesh n * x i
def green (n : ℕ) (x : Site) : ℝ :=
  (2 * Real.pi * mesh n)⁻¹ ^ 3 *
    ∫ θ : Space in Icc (fun _ => -Real.pi) (fun _ => Real.pi),
      Real.cos (∑ i, θ i * x i) /
        (1 + 4 / mesh n ^ 2 * ∑ i, Real.sin (θ i / 2) ^ 2)
def counterterm (n : ℕ) (l : ℝ) : ℝ :=
  -12 * l * green n 0 + 96 * l ^ 2 * mesh n ^ 3 * ∑' x : Site, green n x ^ 3
structure Parameters where
  coupling : ℝ
  positive : 0 < coupling
  mass : ℝ
  field : ℝ
def Parameters.bare (p : Parameters) (n : ℕ) := 1 + p.mass + counterterm n p.coupling
def diagonal (p : Parameters) (n : ℕ) := 6 * mesh n + mesh n ^ 3 * p.bare n
def adj {R : Type} [Ring R] (x y : Fin 3 → R) : Prop :=
  ∃ i : Fin 3, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j
def side (s : ℕ) : ℕ := 2 * (s+1)
def period (n s : ℕ) : ℕ := side s * 2 ^ (n+1)
instance (n s : ℕ) : NeZero (period n s) := ⟨by unfold period side; positivity⟩
abbrev Torus (n s : ℕ) := Fin 3 → ZMod (period n s)
def interaction {V : Type} (n : ℕ) (edge : V → V → Prop) (x y : V) : ℝ :=
  if edge x y then mesh n else 0
def law {V : Type} [Fintype V] (p : Parameters) (n : ℕ)
    (edge : V → V → Prop) (boundary : V → ℝ) : ProbabilityMeasure (V → ℝ) :=
  gibbsLaw (interaction n edge) (fun i => mesh n ^ 3 * p.field + boundary i)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    (fun _ => mul_pos p.positive (pow_pos (show 0 < mesh n from pow_pos (inv_pos.mpr zero_lt_two) _) 3))
def periodic (p : Parameters) (n s : ℕ) : ProbabilityMeasure (Torus n s → ℝ) :=
  law p n adj (fun _ => 0)
def susceptibility (p : Parameters) (n s : ℕ) : ℝ :=
  mesh n ^ 3 * ∑ x : Torus n s,
    ∫ φ, φ 0 * φ x ∂(periodic {p with field := 0} n s : Measure (Torus n s → ℝ))
def UniformSusceptibility (p : Parameters) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s, susceptibility p n s ≤ C
def hotMasses (p : Parameters) : Set ℝ :=
  {m | UniformSusceptibility {p with mass := m, field := 0}}
def criticalMass (p : Parameters) := sInf (hotMasses p)
def IsCube (n : ℕ) (B : Finset Site) : Prop :=
  ∃ (center : Space) (r : ℝ), 0 < r ∧ ∀ x, x ∈ B ↔ ‖point n x - center‖ < r
def shift (x : Site) (i : Fin 3) (k : ℤ) : Site := x + Pi.single i k
def exteriorSites (B : Finset Site) : Finset Site :=
  (B.biUnion fun x => Finset.univ.biUnion fun i : Fin 3 =>
    {shift x i 1, shift x i (-1)}) \ B
abbrev Pins (B : Finset Site) := ↥(exteriorSites B) → ℝ
def admissible (n : ℕ) {B : Finset Site} (η : Pins B) : Prop :=
  ∀ y, |η y| ≤ (mesh n)⁻¹
def pinned (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    ProbabilityMeasure (↥B → ℝ) :=
  law p n (fun x y : ↥B => adj x.val y.val)
    (fun x => ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y)
end QuarticField
section
open scoped Distributions ContDiff
namespace QuarticField
abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤
abbrev Field := Test → ℝ
abbrev State := ProbabilityMeasure Field
def regionTests (U : Set Space) := {f : Test | tsupport f ⊆ U}
def observe (U : Set Space) (X : Field) : ↥(regionTests U) → ℝ := fun f => X f.val
abbrev regionSigma (U : Set Space) : MeasurableSpace Field :=
  MeasurableSpace.comap (observe U) inferInstance
def marginal (P : State) (U : Set Space) :=
  (P : Measure Field).map (observe U)
def exterior (D : Set Space) := (closure D)ᶜ
def Regular (D : Set Space) : Prop :=
  IsOpen D ∧ ∀ x ∈ frontier D, ∃ g : Space → ℝ, ∃ U ∈ 𝓝 x,
    ContDiffOn ℝ 2 g U ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
      ∀ y ∈ U, y ∈ D ↔ g y < 0
def BoundedDomain (D : Set Space) := Regular D ∧ Bornology.IsBounded D
abbrev Jet := (j : Fin 4) → Lp (Space [×j.val]→L[ℝ] ℝ) 2 (volume : Measure Space)
def jet (f : Test) : Jet := fun j =>
  ((f.contDiff.continuous_iteratedFDeriv (m := j.val) (by simp)).memLp_of_hasCompactSupport
    (f.hasCompactSupport.iteratedFDeriv j.val)).toLp _
def sobolev3 (f : Test) : ℝ := ‖jet f‖
def LocallyHMinus3 (X : Field) : Prop :=
  (∀ f g : Test, X (f + g) = X f + X g) ∧
  (∀ (c : ℝ) (f : Test), X (c • f) = c * X f) ∧
  ∀ K : Set Space, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ regionTests K, ∀ g ∈ regionTests K,
      |X f - X g| ≤ C * dist (jet f) (jet g)
abbrev SobolevField := {X : Field // LocallyHMinus3 X}
def FieldLaw (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure SobolevField, ν.map Subtype.val = P
def LocalConvergence (X : ℕ → Field) (Y : Field) : Prop :=
  ∀ K : Set Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ f ∈ regionTests K, sobolev3 f ≤ 1 → |X n f - Y f| < ε
def ContinuousObservable (F : Field → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ X, |F X| ≤ C) ∧
    ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y →
      LocalConvergence X Y → Tendsto (fun n => F (X n)) atTop (𝓝 (F Y))
def LocalWeak (P : ℕ → State) (Q : State) : Prop :=
  FieldLaw Q ∧ (∀ n, FieldLaw (P n)) ∧
  ∀ F, ContinuousObservable F →
    Tendsto (fun n => ∫ X, F X ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, F X ∂(Q : Measure Field)))
def boxField (n : ℕ) (B : Finset Site) (φ : ↥B → ℝ) : Field :=
  fun f => mesh n ^ 3 * ∑ x, f (point n x.val) * φ x
def Mixture (p : Parameters) (n : ℕ) (B : Finset Site) (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure (Pins B),
    (∀ᵐ η ∂(ν : Measure (Pins B)), admissible n (B := B) η) ∧
    ∀ A : Set Field, MeasurableSet A →
      (P : Measure Field) A = ∫⁻ η,
        (pinned p n B η : Measure (↥B → ℝ)) ((boxField n B) ⁻¹' A)
        ∂(ν : Measure (Pins B))
def Exhausts (n : ℕ → ℕ) (B : ℕ → Finset Site) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, IsCube (n j) (B j)) ∧
  ∀ R : ℝ, ∀ᶠ j in atTop, ∀ x, ‖point (n j) x‖ ≤ R → x ∈ B j
def BoxLimit (p : Parameters) (P : State) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ℕ → Finset Site) (Q : ℕ → State),
    Exhausts n B ∧ (∀ j, Mixture p (n j) (B j) (Q j)) ∧ LocalWeak Q P
def torusField (n s : ℕ) (φ : Torus n s → ℝ) : Field :=
  fun f => mesh n ^ 3 * ∑' x : Site, f (point n x) * φ (fun i => (x i : ZMod (period n s)))
def torusState (p : Parameters) (n s : ℕ) : State :=
  (periodic p n s).map (torusField n s)
def Reference (p : Parameters) (s : ℕ) (P : State) : Prop :=
  (∃ j : ℕ, side s = 2 ^ j) ∧ LocalWeak (fun n => torusState p n s) P
def chart (s : ℕ) := Metric.ball (0 : Space) ((side s : ℝ) / 2)
def Encloses (U : Set Space) (s : ℕ) : Prop :=
  ∃ z : Space, closure U ⊆ Metric.ball z ((side s : ℝ) / 2)
def LocallyNormal (p : Parameters) (P : State) : Prop :=
  FieldLaw P ∧ ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∃ s T, Encloses U s ∧ Reference p s T ∧ marginal P U ≪ marginal T U
end QuarticField
end
namespace QuarticField
namespace Cut
open LatticeGibbs.Quartic
variable {V : Type} [Fintype V]
def volumeLaw (J : V → V → ℝ) (h : V → ℝ) (a l b : ℝ) :=
  gibbsMeasure J h (fun _ => 6*a + a^3*b) (fun _ => l*a^3)
def spinMean (μ : Measure (V → ℝ)) (i : V) : ℝ := ∫ φ, φ i ∂μ
end Cut
namespace Cut
open Finset
variable {R : Type} [Ring R]
def freeBonds (n : ℕ) (F : Finset (Fin 3 → R)) (i j : ↥F) : ℝ :=
  interaction n adj i.val j.val
end Cut
namespace Geometry
open Finset
def cube (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)
def radius (x : Site) := Finset.univ.sup fun i => (x i).natAbs
variable {I : Type} [Fintype I]
variable {n s : ℕ}
def lift (x y : Torus n s) : Site := fun i => (x i - y i).valMinAbs
end Geometry
open LatticeGibbs.Quartic
open Cut
namespace Inputs
structure SpinInequalities : Prop where
    covariance : ∀ (V : Type) [Fintype V] (J : V → V → ℝ) (a l b : ℝ),
    0 < a → 0 < l → (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) →
    ∀ (h : V → ℝ) (i j : V),
    let μ := volumeLaw J h a l b
    let v := (∫ φ, φ i * φ j ∂μ) - spinMean μ i * spinMean μ j
    0 ≤ v ∧ v ≤ ∫ φ, φ i * φ j ∂volumeLaw J 0 a l b
    gks : ∀ (V : Type) [Fintype V] (J : V → V → ℝ) (a l b : ℝ),
    0 < a → 0 < l → (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) →
    ∀ (h : V → ℝ), 0 ≤ h → ∀ i : V,
    let μ := volumeLaw J h a l b
    (∫ φ, φ i ^ 2 ∂μ) * (∫ φ, φ i ∂μ) ≤ ∫ φ, φ i ^ 3 ∂μ
end Inputs
namespace Critical
open Cut LatticeGibbs.Quartic Real ProbabilityTheory
variable {V : Type} [Fintype V] [DecidableEq V]
variable {J : V → V → ℝ} {a l b C : ℝ}
def threshold (a : ℝ) := a ^ (-(7/8 : ℝ))
end Critical
namespace Threshold
def chi (p : Parameters) (m : ℝ) (n s : ℕ) :=
  susceptibility {p with mass := m, field := 0} n s
def spatialSecond (p : Parameters) (m : ℝ) (n s : ℕ) :=
  chi p m n s / (side s : ℝ)^3
def refIndex (j : ℕ) : ℕ := 2^j - 1
def differential (p : Parameters) : Prop :=
  ∃ C : ℝ, ∀ (n s : ℕ) (m τ : ℝ), 0 < τ →
    τ ≤ 1 / chi p m n s + C / Real.sqrt (chi p m n s) +
      3 * (4 * p.coupling) * (spatialSecond p (m-τ) n s - spatialSecond p m n s)
def criticalLower (p : Parameters) (d : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    c * (side (refIndex j) : ℝ) * Real.sqrt (side (refIndex j) : ℝ) ≤
      chi p (d n) n (refIndex j)
end Threshold
open LatticeGibbs.Quartic
namespace PeriodicMass
def torus (p : Parameters) (s n : ℕ) (m : ℝ) :=
  periodic {p with mass := m, field := 0} n s
end PeriodicMass
open LatticeGibbs.Quartic
namespace Affine
variable {I : Type} [Fintype I]
variable (J : I → I → ℝ) (h r l g m : I → ℝ)
def move (b d : I → ℝ) (t : ℝ) (i : I) := b i + t*d i
end Affine
namespace Surface
open Finset
variable {I : Type*} [Fintype I]
def square (m v : I → ℝ) := ∑ i, m i * v i ^ 2
end Surface
namespace Surface
open LatticeGibbs.Quartic
variable {I : Type} [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ)
def pair (i j : I) : ℝ :=
  ∫ φ, φ i * φ j ∂gibbsMeasure J 0 r (fun _ => L)
def penalized (m : I → ℝ) (k : ℝ) := pair J (fun i => r i + k*m i) L
end Surface
namespace Inputs
open LatticeGibbs.Quartic Surface
def FirstSkeleton : Prop :=
  ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ),
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → (∀ i, J i i = 0) → 0 < L →
    ∀ i y, let P := pair J r L
    3 * P i i * P i y - (∫ φ, φ i ^ 3 * φ y ∂gibbsMeasure J 0 r (fun _ => L)) ≤
      24 * L * ∑ j, P i j ^ 3 * P j y
end Inputs
open LatticeGibbs.Quartic
namespace Surface
variable {I : Type} [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ)
def squaredCov (i y u : I) :=
  (∫ φ, φ u ^ 2 * (φ i * φ y) ∂gibbsMeasure J 0 r (fun _ => L)) -
    (∫ φ, φ u ^ 2 ∂gibbsMeasure J 0 r (fun _ => L)) * pair J r L i y
end Surface
namespace Inputs
open Surface
structure PairInequalities : Prop where
  positive : ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ),
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → 0 < L →
    ∀ i y, 0 ≤ pair J r L i y
  four : ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ),
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → 0 < L →
    ∀ i y u, 0 ≤ squaredCov J r L i y u ∧
      squaredCov J r L i y u ≤ 2 * pair J r L i u * pair J r L u y
end Inputs
namespace Surface
open QuarticField.Geometry Finset Real
variable {n s : ℕ}
def base (p : Parameters) (n s : ℕ) : Torus n s → Torus n s → ℝ :=
  pair (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n^3)
end Surface
open LatticeGibbs.Quartic
namespace Surface
variable {I : Type} [Fintype I]
def pinnedPair (J : I → I → ℝ) (r : I → ℝ) (L : ℝ) (m : I → ℝ) (x y : I) :=
  if hx : m x = 0 then
    if hy : m y = 0 then
      pair (I := {i : I // m i = 0}) (fun i j => J i.val j.val)
        (fun i => r i.val) L ⟨x, hx⟩ ⟨y, hy⟩
    else 0
  else 0
def crossing (J : I → I → ℝ) (m : I → ℝ) (u t : I) :=
  if m u = 0 ∧ m t ≠ 0 then J u t else 0
end Surface
namespace Inputs
open Surface
def SimonLieb : Prop :=
  ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r m : I → ℝ) (L k : ℝ),
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → (∀ i, J i i = 0) → 0 < L →
    ∀ x y, m x = 0 → m y ≠ 0 →
    penalized J r L m k x y ≤
      ∑ t, ∑ u, pinnedPair J r L m x u * crossing J m u t * penalized J r L m k t y
end Inputs
namespace Geometry
open Finset
abbrev Box (r : ℕ) := ↥(cube r)
def center (r : ℕ) : Box r := ⟨0, Fintype.mem_piFinset.mpr fun _ =>
  Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩⟩
def extent (n r : ℕ) := mesh n * ((r : ℝ) + 1)
end Geometry
open QuarticField.Geometry
namespace Surface
variable {n s r : ℕ}
def cubePair (p : Parameters) (n r : ℕ) :=
  pair (Cut.freeBonds n (cube r)) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3)
end Surface
namespace Inputs
open Surface
def AddBonds : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (f : I → V) (J : I → I → ℝ)
    (K : V → V → ℝ) (r : V → ℝ) (L : ℝ), Function.Injective f → 0 < L →
    (∀ i j, J i j = J j i) → (∀ i j, K i j = K j i) →
    (∀ i j, 0 ≤ J i j) → (∀ i j, 0 ≤ K i j) → (∀ i j, J i j ≤ K (f i) (f j)) →
    ∀ i j, pair J (fun u => r (f u)) L i j ≤ pair K r L (f i) (f j)
def SmallCubes (p : Parameters) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ n r : ℕ, extent n r ≤ δ →
    ∀ w : Box r, mesh n * (radius w.val : ℝ) ≤ extent n r / 2 →
      green n w.val - cubePair p n r (center r) w ≤ K / extent n r
def GreenLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ w : Site, mesh n * (radius w : ℝ) ≤ 1 →
    c / (mesh n * (radius w : ℝ) + mesh n) ≤ green n w
end Inputs
namespace Critical
open QuarticField.Geometry
variable {n s R : ℕ}
def width (n R : ℕ) := R * 2^(n+1)
def wrap (n s : ℕ) (u : Site) : Torus n s := fun i => u i
end Critical
namespace Inputs
open Threshold
def sites (r : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(r:ℤ)) (fun _ => (r:ℤ))
def freePair (p : Parameters) (n : ℕ) (b : ℝ) (r : ℕ) (x : Site) : ℝ :=
  let B := sites r
  let q : Parameters := {p with field := 0, mass := b - 1 - counterterm n p.coupling}
  let spin (φ : ↥B → ℝ) (y : Site) := if h : y ∈ B then φ ⟨y, h⟩ else 0
  ∫ φ, spin φ 0 * spin φ x ∂(pinned q n B (fun _ => 0)).toMeasure
def summableMasses (p : Parameters) (n : ℕ) :=
  {b : ℝ | ∃ G : Site → ℝ, Summable G ∧
    ∀ x, Tendsto (fun r => freePair p n b r x) atTop (𝓝 (G x))}
def bareCritical (p : Parameters) (n : ℕ) := sInf (summableMasses p n)
def adjusted (p : Parameters) (n : ℕ) := bareCritical p n - counterterm n p.coupling - 1
def greenAt (v : ℝ) (n : ℕ) (x : Site) : ℝ :=
  (2 * Real.pi * mesh n)⁻¹ ^ 3 *
    ∫ θ : Space in Icc (fun _ => -Real.pi) (fun _ => Real.pi),
      Real.cos (∑ i, θ i * x i) /
        (v + 4 / mesh n ^ 2 * ∑ i, Real.sin (θ i / 2) ^ 2)
def zhaoTerm (u v : ℝ) (n : ℕ) : ℝ :=
  -3 * u * greenAt v n 0 + 6 * u ^ 2 * (mesh n ^ 3 * ∑' x : Site, greenAt v n x ^ 3)
def CriticalWindow (p : Parameters) : Prop :=
  (∀ᶠ n in atTop, (summableMasses p n).Nonempty ∧ BddBelow (summableMasses p n)) ∧
  ∃ v M b : ℝ, 0 < v ∧
    (∀ᶠ n in atTop, |bareCritical p n - zhaoTerm (4*p.coupling) v n| ≤ M) ∧
    Tendsto (fun n => zhaoTerm (4*p.coupling) v n - zhaoTerm (4*p.coupling) 1 n)
      atTop (𝓝 b)
def HotColdWindow (p : Parameters) : Prop :=
  ∀ D τ : ℝ, 0 < D → 0 < τ → ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ m : ℝ, |m - adjusted p n| ≤ D →
      (adjusted p n + τ ≤ m → chi p m n (refIndex j) ≤ C) ∧
      (m + τ ≤ adjusted p n → c ≤ spatialSecond p m n (refIndex j))
def ZhaoEstimates (p : Parameters) : Prop :=
  CriticalWindow p ∧ HotColdWindow p ∧
    criticalLower p (adjusted p) ∧ differential p
end Inputs
open QuarticField.Geometry Cut LatticeGibbs.Quartic
namespace Inputs
def EnlargeMean : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (e : I → V) (J : I → I → ℝ)
    (K : V → V → ℝ) (h : I → ℝ) (g : V → ℝ) (a l b : ℝ),
    Function.Injective e → 0 < a → 0 < l →
    (∀ i j, J i j = J j i) → (∀ i j, K i j = K j i) →
    (∀ i j, 0 ≤ J i j) → (∀ i j, 0 ≤ K i j) → (∀ i j, J i j ≤ K (e i) (e j)) →
    0 ≤ h → 0 ≤ g → (∀ i, h i ≤ g (e i)) → ∀ i,
      spinMean (volumeLaw J h a l b) i ≤ spinMean (volumeLaw K g a l b) (e i)
def criticalBox (p : Parameters) (n d : ℕ) (h : Site → ℝ) :=
  volumeLaw (freeBonds n (Geometry.cube d)) (fun i => h i.val)
    (mesh n) p.coupling (bareCritical p n)
def atOrigin (p : Parameters) (n d : ℕ) (h : Site → ℝ) :=
  spinMean (criticalBox p n d h) (Geometry.center d)
def atPair (p : Parameters) (n d : ℕ) (z : Site) : ℝ :=
  if h : z ∈ Geometry.cube d then
    ∫ φ, φ (Geometry.center d) * φ ⟨z,h⟩ ∂criticalBox p n d 0
  else 0
def distantField (n R : ℕ) (z : Site) :=
  if (R : ℝ) ≤ mesh n * (radius z : ℝ) then 12*mesh n*Critical.threshold (mesh n) else 0
def spatialScale (G : Site → ℝ) (n R : ℕ) :=
  mesh n^3 * (∑ x ∈ Geometry.cube (Critical.width n R), G x) / (R:ℝ)^3
def CriticalScales (p : Parameters) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    -C ≤ mesh n * bareCritical p n ∧
    ∃ G : Site → ℝ, (∀ z, 0 ≤ G z) ∧
      (∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z))) ∧
      (∀ R : ℕ, 1 ≤ R → spatialScale G n R ≤ C / R) ∧
      (∀ R : ℕ, 1 ≤ R → ∃ u : ℝ,
        Tendsto (fun d => atOrigin p n d (distantField n R)) atTop (𝓝 u) ∧
        u^2 ≤ C * spatialScale G n R)
end Inputs
open ProbabilityTheory
def surfaceMeasure (S : Set Space) : Measure Space :=
  (ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3))).map
      (fun x => (fun i => x i : Space))).restrict S
def Approximates (U S : Set Space) (f : Test) (g : ℕ → Test) : Prop :=
  (∀ n, g n ∈ regionTests U) ∧
  (∀ W : Set Space, IsOpen W → tsupport f ∩ S ⊆ W →
    ∀ᶠ n in atTop, tsupport (g n) ⊆ W) ∧
  (∃ K : Set Space, IsCompact K ∧ ∀ n, g n ∈ regionTests K) ∧
  (∃ C : ℝ, ∀ n x (r : ℝ), 0 < r →
    (∫ y in Metric.ball x r, |g n y|) ≤ C * r ^ 2) ∧
  ∀ ψ : Space → ℝ, Continuous ψ →
    Tendsto (fun n => ∫ y, ψ y * g n y) atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure S))
abbrev Trace := ℕ → ℝ
abbrev TraceMap := Field → Trace
def DenseOnSurface (S : Set Space) (f : ℕ → Test) : Prop :=
  ∀ g : Test, ∃ K : Set Space, IsCompact K ∧ tsupport g ⊆ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ n, tsupport (f n) ⊆ K ∧ ∀ x ∈ S, |f n x - g x| < ε
def ReadFrom (P : State) (U : Set Space) (γ : TraceMap) : Prop :=
  ∃ version : TraceMap, Measurable[regionSigma U] version ∧
    γ =ᵐ[(P : Measure Field)] version
def SharpTrace (D : Set Space) (family : Set State) (γ : TraceMap) : Prop :=
  Measurable γ ∧
  (∀ P ∈ family, ReadFrom P D γ ∧ ReadFrom P (exterior D) γ) ∧
  ∃ f : ℕ → Test, DenseOnSurface (frontier D) f ∧
    ∀ i U, U = D ∨ U = exterior D →
      (∃ g : ℕ → Test, Approximates U (frontier D) (f i) g) ∧
      ∀ g, Approximates U (frontier D) (f i) g →
        ∀ P ∈ family, TendstoInMeasure (P : Measure Field) (fun n X => X (g n))
          atTop (fun X => γ X i)
abbrev Inside (D : Set Space) := ↥(regionTests D) → ℝ
abbrev InteriorKernel (D : Set Space) := Kernel Trace (Inside D)
def conditionalLaw (P : State) (D U : Set Space) (γ : TraceMap)
    (K : InteriorKernel D) : Prop :=
  ∀ A : Set (Inside D), MeasurableSet A →
    (fun X => (K (γ X)).real A) =ᵐ[(P : Measure Field)]
      (P : Measure Field)[(observe D ⁻¹' A).indicator (fun _ => (1 : ℝ)) | regionSigma U]
def periodicExterior (s : ℕ) (D : Set Space) : Set Space :=
  {x | ∀ k : Site, (fun i => x i + (side s : ℝ) * k i) ∉ closure D}
def resamples (P : State) (U : Set Space) (R : Kernel Field Field) : Prop :=
  ∀ f : Field → ℝ, Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
    (fun X => ∫ Y, f Y ∂R X) =ᵐ[(P : Measure Field)] (P : Measure Field)[f | regionSigma U]
def resamplingLaw (P : State) (D U : Set Space) (γ : TraceMap)
    (k : InteriorKernel D) (R : Kernel Field Field) : Prop :=
  IsMarkovKernel R ∧
  (∀ X, ∃ ν : ProbabilityMeasure SobolevField,
    (ν : Measure SobolevField).map Subtype.val = R X) ∧
  (∀ᵐ X ∂(P : Measure Field), (R X).map (observe D) = k (γ X)) ∧
  resamples P U R
def consistent (P : State) (R T : Kernel Field Field) : Prop :=
  (R ∘ₖ T) =ᵐ[(P : Measure Field)] T ∧ (T ∘ₖ R) =ᵐ[(P : Measure Field)] T
abbrev Domain := {D : Set Space // BoundedDomain D}
structure Specification where
  trace : Domain → TraceMap
  inside : ∀ D : Domain, InteriorKernel D.val
  resample : Domain → Kernel Field Field
  onTorus : ℕ → Domain → Kernel Field Field
def DLR (p : Parameters) (K : Specification) (P : State) : Prop :=
  LocallyNormal p P ∧ ∀ D : Domain,
    conditionalLaw P D.val (exterior D.val) (K.trace D) (K.inside D)
def referenceFamily (p : Parameters) (D : Domain) (s₀ : ℕ) : Set State :=
  {P | ∃ s ≥ s₀, Encloses D.val s ∧ Reference p s P}
def validFor (p : Parameters) (D : Domain) (s₀ : ℕ) (γ : TraceMap)
    (k : InteriorKernel D.val) : Prop :=
  IsMarkovKernel k ∧
  (∀ t, ∃ ν : ProbabilityMeasure SobolevField,
    (ν : Measure SobolevField).map (fun X => observe D.val X.val) = k t) ∧
  (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
    conditionalLaw P D.val (periodicExterior s D.val) γ k) ∧
  (∀ P, BoxLimit p P → conditionalLaw P D.val (exterior D.val) γ k)
def CommonLaws (p : Parameters) (K : Specification) : Prop :=
  (∃ s₀ : ℕ, (∀ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) → ∃! T, Reference p s T) ∧
    ∀ D : Domain,
      let family := referenceFamily p D s₀ ∪ {P | BoxLimit p P}
      SharpTrace D.val (family ∪ {P | LocallyNormal p P}) (K.trace D) ∧
      (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
        ReadFrom P (periodicExterior s D.val) (K.trace D) ∧
        resamplingLaw P D.val (periodicExterior s D.val)
          (K.trace D) (K.inside D) (K.onTorus s D) ∧
        ∀ E : Domain, D.val ⊆ E.val → Encloses E.val s →
          consistent P (K.onTorus s D) (K.onTorus s E)) ∧
      validFor p D s₀ (K.trace D) (K.inside D) ∧
      (∀ k, validFor p D s₀ (K.trace D) k → ∀ P ∈ family,
        k =ᵐ[(P : Measure Field).map (K.trace D)] K.inside D) ∧
      (∀ P, BoxLimit p P → resamplingLaw P D.val (exterior D.val)
        (K.trace D) (K.inside D) (K.resample D)) ∧
      (∀ E : Domain, D.val ⊆ E.val → ∀ P, BoxLimit p P →
        consistent P (K.resample D) (K.resample E)))
def UniformDensities (p : Parameters) : Prop :=
  ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∀ s T, Encloses U s → Reference p s T →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ P, BoxLimit p P →
        marginal P U ≤ C • marginal T U ∧ marginal T U ≤ C • marginal P U
def BoundedMarkov (p : Parameters) (K : Specification) : Prop :=
  CommonLaws p K ∧ (∃ P, BoxLimit p P) ∧
  (∀ P, BoxLimit p P ↔ DLR p K P) ∧ UniformDensities p ∧
  (p.field ≠ 0 ∨ UniformSusceptibility p → ∃! P, DLR p K P)
end QuarticField
section
open scoped Distributions ContDiff
namespace QuarticField
def translateTest (z : Space) (f : Test) : Test :=
  ⟨fun x => f (x + -z), f.contDiff.comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-z)), fun _ _ => trivial⟩
def translateField (z : Space) (X : Field) : Field := fun f => X (translateTest z f)
def Invariant (P : State) : Prop := ∀ z, P.map (translateField z) = P
def UnitSmear (f : Test) := (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1
def HasMean (P : State) (m : ℝ) : Prop :=
  ∀ f : Test, Integrable (fun X => X f) (P : Measure Field) ∧
    (∫ X, X f ∂(P : Measure Field)) = m * ∫ x, f x
def Opposite (P Q : State) := ∃ m : ℝ, 0 < m ∧ HasMean P m ∧ HasMean Q (-m)
def pair (P : State) (f g : Test) (z : Space) : ℝ :=
  ∫ X, X f * X (translateTest z g) ∂(P : Measure Field)
def PowerBounds (F : Space → ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 0 < R ∧ ∀ z, R ≤ ‖z‖ →
    c / (‖z‖ * Real.sqrt ‖z‖) ≤ F z ∧ F z ≤ C / ‖z‖
def CriticalDecay (P : State) : Prop :=
  HasMean P 0 ∧ ∀ f g, UnitSmear f → UnitSmear g →
    (∀ z, Integrable (fun X => X f * X (translateTest z g)) (P : Measure Field)) ∧
    PowerBounds (pair P f g) ∧ (∀ z, 0 ≤ pair P f g z) ∧
    (∫⁻ z, ENNReal.ofReal (pair P f g z)) = ⊤
def PhaseBoundary (p : Parameters) (K : Specification) : Prop :=
  (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
  hotMasses p = Ioi (criticalMass p) ∧
  (p.field = 0 →
    ((∃! P, DLR p K P) ↔ criticalMass p ≤ p.mass) ∧
    (p.mass < criticalMass p → ∃ P Q, DLR p K P ∧ DLR p K Q ∧ P ≠ Q ∧
      Invariant P ∧ Invariant Q ∧ Opposite P Q) ∧
    (p.mass = criticalMass p → ∀ P, DLR p K P → CriticalDecay P))
def Below (P Q : State) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Test), (∀ i x, 0 ≤ f i x) →
    ∀ F : (Fin n → ℝ) → ℝ, Monotone F → ContDiff ℝ ∞ F →
    (∃ C : ℝ, ∀ x, |F x| ≤ C ∧ ‖fderiv ℝ F x‖ ≤ C) →
      (∫ X, F (fun i => X (f i)) ∂(P : Measure Field)) ≤
      ∫ X, F (fun i => X (f i)) ∂(Q : Measure Field)
def Endpoints (p : Parameters) (K : Specification) (lo hi : State) : Prop :=
  DLR p K lo ∧ DLR p K hi ∧ ∀ P, DLR p K P → Below lo P ∧ Below P hi
abbrev traceSigma (γ : TraceMap) : MeasurableSpace Field :=
  MeasurableSpace.comap γ inferInstance
def Separated (P : State) (D : Set Space) (γ : TraceMap) : Prop :=
  let μ : Measure Field := P.toMeasure
  ∀ A B : Set Field, MeasurableSet[regionSigma D] A →
    MeasurableSet[regionSigma (exterior D)] B →
    μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | traceSigma γ] =ᵐ[μ]
      μ[A.indicator (fun _ => (1 : ℝ)) | traceSigma γ] * μ[B.indicator (fun _ => (1 : ℝ)) | traceSigma γ]
def SpatialMarkov (P : State) : Prop := ∀ D, Regular D →
  ∃ γ, SharpTrace D {P} γ ∧ Separated P D γ
def UnboundedMarkov (p : Parameters) (K : Specification) : Prop :=
  (∃ lo hi, Endpoints p K lo hi) ∧
  (∀ lo hi, Endpoints p K lo hi → SpatialMarkov lo ∧ SpatialMarkov hi) ∧
  ((∃! P, DLR p K P) → ∀ P, DLR p K P → SpatialMarkov P)
def MainResults : Prop := ∀ p : Parameters, ∃ K : Specification,
  BoundedMarkov p K ∧ PhaseBoundary p K ∧ UnboundedMarkov p K
end QuarticField
end
namespace QuarticField
def cube (n R : ℕ) : Finset Site :=
  let k := (R : ℤ) * 2^(n+1)
  Finset.Icc (fun _ => 1 - k) (fun _ => k - 1)
open LatticeGibbs.Quartic Surface
namespace Inputs
def Lebowitz : Prop :=
  ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ),
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → 0 < L →
    ∀ i j k l, let G := Surface.pair J r L
    (∫ φ, (φ i * φ j) * (φ k * φ l) ∂gibbsMeasure J 0 r (fun _ => L)) ≤
      G i j*G k l + G i k*G j l + G i l*G j k
end Inputs
open PeriodicMass Threshold
namespace Inputs
def ChartMoments (p : Parameters) : Prop :=
  ∀ (m : ℝ) (s : ℕ) (f : Test), tsupport f ⊆ chart s →
    ∃ B : ℝ, ∀ᶠ n in atTop, let μ := (torus p s n m).toMeasure
      let X := fun φ => torusField n s φ f
      Integrable (fun φ => Real.exp (X φ)) μ ∧
      Integrable (fun φ => Real.exp (-X φ)) μ ∧
      (∫ φ, Real.exp (X φ) ∂μ) ≤ B ∧ (∫ φ, Real.exp (-X φ) ∂μ) ≤ B
end Inputs
namespace Infrared
open Finset
variable {I : Type} [Fintype I]
def L (J : I → I → ℝ) (v : I → ℝ) (i : I) := ∑ j, J i j * (v i - v j)
def corr (G : I → I → ℝ) (i : I) (q : I → ℝ) := ∑ j, G i j * q j
def form (G : I → I → ℝ) (u v : I → ℝ) := ∑ i, u i * corr G i v
def Dominated (J G : I → I → ℝ) :=
  ∀ v, form G (L J v) (L J v) ≤ ∑ i, v i * L J v i
def charge (x i : I) : ℝ := if i = x then 1 else 0
end Infrared
namespace Inputs
open Infrared
def GaussianDomination (p : Parameters) : Prop :=
  ∀ n s, Dominated (interaction n adj) (Surface.base p n s)
end Inputs
namespace Infrared
open QuarticField.Geometry
variable {n s : ℕ}
def radius (x y : Torus n s) := Geometry.radius (lift x y)
def rad (x y : Torus n s) := extent n (radius x y)
structure Column (x : Torus n s) (r : ℕ) (K : ℝ) (v : Torus n s → ℝ) : Prop where
  zero : ∀ y, r < radius x y → v y = 0
  nonneg : ∀ y, 0 ≤ v y
  equation : ∀ y, radius x y ≤ r →
    L (interaction n adj) v y + mesh n^3 * v y = charge x y
  bound : ∀ y, radius x y ≤ r → v y ≤ K / rad x y
  face : ∀ y, radius x y = r → v y ≤ K * mesh n / extent n r ^ 2
  near : ∀ y, mesh n * radius x y ≤ extent n r/2 →
    |green n (lift x y) - v y| ≤ K / extent n r
end Infrared
namespace Inputs
def DirichletColumns : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ (s r : ℕ), Geometry.extent n r ≤ 1/20 →
    ∀ x : Torus n s, ∃ v, Infrared.Column x r K v
end Inputs
open LatticeGibbs.Quartic
namespace Buffered
variable {n : ℕ} {I : Type} [Fintype I]
def quad (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => diagonal p n
def quartic (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => p.coupling * mesh n ^ 3
end Buffered
namespace Laplace
open QuarticField.Affine LatticeGibbs.Quartic Cut
variable {p : Parameters} {n s : ℕ}
def fieldLaw (p : Parameters) (n s : ℕ) (h : Torus n s → ℝ) :=
  volumeLaw (interaction n adj) h (mesh n) p.coupling (p.bare n)
end Laplace
namespace Inputs
open Laplace Cut
def GHS (p : Parameters) : Prop :=
  ∀ (n s : ℕ) (h : Torus n s → ℝ), 0 ≤ h → ∀ j,
    ConcaveOn ℝ (Set.Ici 0)
      (fun t : ℝ => spinMean (fieldLaw p n s (fun i => t * h i)) j)
end Inputs
open QuarticField.Geometry
namespace HalfCube
def size (n : ℕ) := 2^n-1
def plus (n : ℕ) : Pins (Geometry.cube (size n)) := fun _ => (mesh n)⁻¹
end HalfCube
namespace Inputs
open HalfCube
def InteriorMean (p : Parameters) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    Cut.spinMean (pinned {p with field := 0} n (Geometry.cube (size n)) (plus n)).toMeasure
      (Geometry.center (size n)) ≤ C
end Inputs
namespace Layer
open LatticeGibbs.Quartic Buffered
def core (n : ℕ) (r : ℝ) := (cube n 1).filter fun z => ‖point n z‖ ≤ r
def rim (n : ℕ) (r : ℝ) := (cube n 1).filter fun z => ‖point n z‖ = 8*r
def free (n : ℕ) (r : ℝ) := (cube n 1).filter fun z => r < ‖point n z‖ ∧ ‖point n z‖ < 8*r
def layer (n : ℕ) (r : ℝ) := (cube n 1).filter fun z => 3*r ≤ ‖point n z‖ ∧ ‖point n z‖ ≤ 7*r
def field (n : ℕ) (r u v : ℝ) (i : ↥(free n r)) : ℝ :=
  (∑ j ∈ core n r, interaction n adj i.val j * u) +
    ∑ j ∈ rim n r, interaction n adj i.val j * v
def bonds (n : ℕ) (r : ℝ) (i j : ↥(free n r)) :=
  interaction n adj i.val j.val
def mass (p : Parameters) (n : ℕ) (r τ : ℝ) (i : ↥(free n r)) :=
  diagonal p n + if i.val ∈ layer n r then mesh n ^ 3 * τ else 0
def Z (p : Parameters) (n : ℕ) (r τ v : ℝ) :=
  partitionFn (bonds n r) (field n r (1/mesh n) v) (mass p n r τ) (quartic p n _)
def gamma (p : Parameters) (n : ℕ) (r τ : ℝ) :=
  2 * Real.log (Z p n r τ (1/mesh n) / Z p n r τ (-(1/mesh n)))
def mean (p : Parameters) (n : ℕ) (r τ u : ℝ) (z : Site) : ℝ :=
  if hz : z ∈ free n r then
    gibbsMean (bonds n r) (field n r u (1/mesh n)) (mass p n r τ) (quartic p n _)
      (fun φ => φ ⟨z,hz⟩)
  else 0
def energy (p : Parameters) (n : ℕ) (r : ℝ) :=
  mesh n ^ 3 * ∑ z ∈ layer n r, (mean p n r 0 (1/mesh n) z)^2
variable {I : Type} [Fintype I]
def integralZ (p : Parameters) (n : ℕ) (J : I → I → ℝ) (h : I → ℝ) :=
  partitionFn J h (quad p n _) (quartic p n _)
def Insertion (p : Parameters) : Prop :=
  ∀ k n : ℕ, 8*mesh k ≤ 1/4 → k ≤ n → ∀ τ : ℝ, 0 ≤ τ →
    gamma p n (mesh k) 0 ≤ gamma p n (mesh k) τ + τ * energy p n (mesh k)
structure Estimates (p : Parameters) (n : ℕ) (r δ C : ℝ) : Prop where
    exit : ∀ M : ℝ, 0 ≤ M →
    (∀ z, ‖point n z‖ = 2*r → mean p n r (25 / δ^2) 0 z ≤ M) →
    Real.tanh (gamma p n r (25 / δ^2) / 4) ≤ C*M
    interior : ∀ z, 3*r ≤ ‖point n z‖ → ‖point n z‖ ≤ 7*r →
    mean p n r (25 / δ^2) 0 z ≤ C
    both : ∀ z ∈ layer n r, |mean p n r 0 (1/mesh n) z| ≤ C
    compare : ∀ M : ℝ, 0 ≤ M →
    (∀ z, ‖point n z‖ = 4*r → mean p n r (25 / δ^2) 0 z ≤ M) →
    ∀ z, ‖point n z‖ = 2*r → mean p n r (25 / δ^2) 0 z ≤ 11/10*M
    step : ∀ z, (∀ y, dist (point n y) (point n z) ≤ δ → y ∈ layer n r) →
    ∀ M : ℝ, 0 ≤ M →
    (∀ y, dist (point n y) (point n z) = δ → mean p n r (25 / δ^2) 0 y ≤ M) →
    mean p n r (25 / δ^2) 0 z ≤ (1/4)*M
def ThinBoxes (p : Parameters) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ l ≥ k,
    ∀ᶠ n in atTop, Estimates p n (mesh k) (mesh l) C
end Layer
end QuarticField
namespace QuarticField.Layer
variable {I : Type} {n : ℕ} {e : I → Site} {S : Finset Site}
def boundarySource (n : ℕ) (e : I → Site) {S : Finset Site} (a : ↥S → ℝ) (i : I) : ℝ :=
  ∑ x : ↥S, interaction n adj (e i) x.val * a x
def CornerExtremum (p : Parameters) : Prop :=
  ∀ k n : ℕ, 8*mesh k ≤ 1/4 → k ≤ n →
    ∀ (I : Type) [Fintype I] (e : I → Site) (J : I → I → ℝ),
    Function.Injective e → (∀ i, e i ∈ free n (mesh k)) →
    (∀ i j, J i j = interaction n adj (e i) (e j)) →
    ∀ (H : I → ℝ) (a : ↥(core n (mesh k)) → ℝ) (b : ↥(rim n (mesh k)) → ℝ),
    (∀ x, |a x| ≤ 1 / mesh n) → (∀ y, |b y| ≤ 1 / mesh n) →
    let A := boundarySource n e a
    let B := boundarySource n e b
    let F := integralZ p n J
    |Real.log (F (H + A + B) * F (H - A - B) / (F (H - A + B) * F (H + A - B)))| ≤
      gamma p n (mesh k) 0
end QuarticField.Layer
namespace QuarticField
open Critical PeriodicMass Threshold
namespace CriticalSmear
def sitePair (p : Parameters) (n s : ℕ) (i j : Site) : ℝ :=
  ∫ φ, φ (wrap n s i) * φ (wrap n s j) ∂(torus p s n (Inputs.adjusted p n)).toMeasure
def SiteBounds (p : Parameters) (c C : ℝ) (n s : ℕ) : Prop :=
  ∀ i j : Site, let r := dist (point n i) (point n j)
    1 ≤ r → r ≤ (side s : ℝ) / 10 →
      c / (r * Real.sqrt r) - C / side s ≤ sitePair p n s i j ∧
      sitePair p n s i j ≤ C / r + C / side s
end CriticalSmear
def Inputs.ZhaoCriticalPairs (p : Parameters) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    CriticalSmear.SiteBounds p c C n (refIndex j)
open PeriodicMass Threshold
namespace Inputs
def SmoothModes (p : Parameters) : Prop :=
  ∃ u A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ j in atTop, ∀ m ∈ Set.Ioo (u+1) (u+2),
    (∀ s ≥ refIndex j, A * Real.exp (-c * side s) ≤ (m-u)/2) →
    ∀ f : Test, ∃ a b : ℝ,
      Tendsto (fun n => ∫ φ, Real.cos (torusField n (refIndex j) φ f)
        ∂(torus p (refIndex j) n m).toMeasure) atTop (𝓝 a) ∧
      Tendsto (fun n => ∫ φ, Real.sin (torusField n (refIndex j) φ f)
        ∂(torus p (refIndex j) n m).toMeasure) atTop (𝓝 b)
end Inputs
open Inputs Threshold
structure PhaseInputs (p : Parameters) : Prop where
  spin : SpinInequalities
  pair : PairInequalities
  four : Lebowitz
  add : AddBonds
  mean : EnlargeMean
  gaussian : ∀ m, GaussianDomination {p with mass := m}
  small : ∀ m, SmallCubes {p with mass := m}
  dir : DirichletColumns
  chart : ChartMoments p
  modes : SmoothModes p
  zhao : ZhaoEstimates p
  scales : CriticalScales p
  pairs : ZhaoCriticalPairs p
  corners : Layer.CornerExtremum p
  thin : Layer.ThinBoxes p
  insertion : Layer.Insertion p
namespace Heat
open Real
def line (n : ℕ) (t : ℝ) (i : ℤ) : ℝ :=
  (2 * π * mesh n)⁻¹ * ∫ θ in Icc (-π) π,
    cos (θ * i) * exp (-(t * (4 / mesh n ^ 2 * sin (θ/2)^2)))
def width (n : ℕ) (t : ℝ) := Real.sqrt (t + mesh n ^ 2)
def LineEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n (t : ℝ), 0 < t → ∀ i : ℤ,
    |line n t i| ≤ C / width n t * exp (-(|mesh n * i| / width n t))
end Heat
end QuarticField
namespace QuarticField.Denoise
open TopologicalSpace
abbrev Vec (d : ℕ) := Fin d → ℝ
end QuarticField.Denoise
namespace QuarticField.Surface
open QuarticField.Geometry
variable {n s : ℕ}
def euclideanTo (S : Set Space) (x : Space) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 '' S)
variable {S : Set Space} {R : ℝ}
end QuarticField.Surface
namespace QuarticField.Inputs
open Surface
def TubularDistanceTaylor (S : Set Space) (r C : ℝ) : Prop :=
  ∀ x : Space, 0 < euclideanTo S x → euclideanTo S x < r →
    ∃ g : Fin 3 → ℝ, (∑ i, g i ^ 2) = 1 ∧ ∀ (i : Fin 3) (t : ℝ),
      |t| ≤ euclideanTo S x / 2 →
      |euclideanTo S (x + Pi.single i t) - euclideanTo S x - t * g i| ≤ C * t ^ 2
end QuarticField.Inputs
open ProbabilityTheory
namespace QuarticField.Posterior
open Denoise
def project {d r : ℕ} (m : Vec r) (b : Fin d → Vec r) (y : Vec r) : Vec d :=
  fun i => ∑ j, m j * b i j * y j
end QuarticField.Posterior
namespace QuarticField
open Denoise
namespace Inputs
def FibreBL : Prop :=
  ∀ {r d : ℕ} (m : Vec r) (b : Fin d → Vec r) (p : Vec r → ℝ)
    (μ : Measure (Vec r)) [IsProbabilityMeasure μ] (c κ L : ℝ) (f : Vec r → ℝ),
    (∀ j, 0 < m j) → 0 < c → 0 < κ → 0 ≤ L →
    Continuous p → (∀ y, 0 < p y) →
    μ = volume.withDensity (fun y => ENNReal.ofReal (c * p y)) →
    (∀ y v, DifferentiableAt ℝ (fun t => -Real.log (p (Affine.move y v t))) 0) →
    (∀ y v, Posterior.project m b v = 0 →
      κ * Surface.square m v ≤ deriv (deriv (fun t => -Real.log (p (Affine.move y v t)))) 0) →
    (∀ y, |f y| ≤ 1) →
    (∀ y z, |f y - f z| ≤ ∑ i, L * m i * |y i - z i|) →
    ∃ g : Vec d → ℝ, Measurable g ∧ (∀ z, |g z| ≤ 1) ∧
      (∫ y, (f y - g (Posterior.project m b y))^2 ∂μ) ≤
        Surface.square m (fun _ => L) / κ
end Inputs
open Inputs
namespace NetRisk
open Surface Threshold
def Tubes : Prop :=
  ∀ D : Domain, (frontier D.val).Nonempty →
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ TubularDistanceTaylor (frontier D.val) r C
structure Estimates : Prop where
  tubes : Tubes
  exit : SimonLieb
  skel : FirstSkeleton
  lower : GreenLower
  bl : FibreBL
variable {p : Parameters}
end NetRisk
end QuarticField
namespace QuarticField.Surface.LocalizePredictor
variable {H Z Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Ω]
section Equilibrium
variable [MeasurableSpace H] {ι : Z → H} {law : Z → Measure H}
structure Equilibrates (μ : Measure Ω) (π : Measure H) (u : ℝ → Ω → H) : Prop where
  start : ∀ᵐ ω ∂μ, u 0 ω = 0
  measurable : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (u t) μ
  limit : ∀ f : H → ℝ, Continuous f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
    Tendsto (fun t : ℝ => ∫ ω, f (u t ω) ∂μ) atTop (𝓝 (∫ x, f x ∂π))
def predictor (law : Z → Measure H) (ι : Z → H) (e : H → ℝ) (z : Z) :=
  ∫ x, e (ι z + x) ∂law z
end Equilibrium
end QuarticField.Surface.LocalizePredictor
namespace QuarticField.Surface.NormalProjection
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
end QuarticField.Surface.NormalProjection
open ProbabilityTheory
namespace QuarticField.ProjectionLoss
section Projection
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
def Tested (μ : Measure Ω) (F : Ω → ℝ) (Z : Ω → E) (p : E → ℝ) : Prop :=
  ∀ g : E → ℝ, Measurable g → (∃ M : ℝ, ∀ z, |g z| ≤ M) →
    (∫ x, F x * g (Z x) ∂μ) = ∫ x, p (Z x) * g (Z x) ∂μ
end Projection
end QuarticField.ProjectionLoss
namespace QuarticField.Surface.SynchronousFibre
open LocalizePredictor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section Stochastic
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
def Trajectories (μ : Measure Ω) (law : Z → Measure H) (ι : Z → H)
    (Q : H →L[ℝ] H) (G : H → H) : Prop :=
  ∀ z z' : Z, ∃ u u' : ℝ → Ω → H,
    Equilibrates μ (law z) u ∧ Equilibrates μ (law z') u' ∧
    ∀ᵐ ω ∂μ, ContinuousWithinAt (fun t => u t ω - u' t ω) (Ici 0) 0 ∧
      ∀ t > 0, HasDerivAt (fun s => u s ω - u' s ω)
        (Q (G (ι z + u t ω) - G (ι z' + u' t ω))) t
end Stochastic
end QuarticField.Surface.SynchronousFibre
namespace QuarticField
open Surface Surface.LocalizePredictor Surface.NormalProjection Surface.SynchronousFibre Denoise
namespace Inputs
def FibreEquilibrium : Prop :=
  ∀ {l q : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Vec l) (U : E l ≃ₗ[ℝ] Vec l) (p : Vec l → ℝ) (c k a : ℝ)
    (ι : E q →L[ℝ] E l) (π : E l →L[ℝ] E q) (Q : E l →L[ℝ] E l)
    (G : E l → E l),
    Measurable Y → 0 < c → 0 < k → 0 < a → Continuous p → (∀ y, 0 < p y) →
    μ.map Y = volume.withDensity (fun y => ENNReal.ofReal (c * p y)) →
    Isometry ι → ContinuousLinearMap.adjoint ι = π → Q = 1 - ι.comp π →
    (∀ x v, HasDerivAt (fun t : ℝ => Real.log (p (U (x + t • v))))
      (k * ⟪v,G x⟫) 0) → LipschitzWith 3 G →
    (∀ x y, Q (x-y) = x-y → ⟪x-y,G x - G y⟫ ≤ -(a * ‖x-y‖^2)) →
    ∃ law : E q → Measure (E l), (∀ z, IsProbabilityMeasure (law z)) ∧
      (∀ e : E l → ℝ, Continuous e → (∀ x, |e x| ≤ 1) →
        ProjectionLoss.Tested μ (fun x => e (U.symm (Y x)))
          (fun x => π (U.symm (Y x))) (predictor law ι e)) ∧
      ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ),
        IsProbabilityMeasure ν ∧ Trajectories ν law ι Q G
end Inputs
open Inputs Threshold
end QuarticField
end
