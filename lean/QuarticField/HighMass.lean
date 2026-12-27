-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FullContinuation
public import QuarticField.DensityPass
public import QuarticField.CommonMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology NNReal
namespace QuarticField

open PeriodicMass Threshold

namespace Inputs

end Inputs

namespace HighMass

variable {P Q : State}

def evaluate (q : SobolevField) : Test →ₗ[ℝ] ℝ where
  toFun := q.val
  map_add' := q.property.1
  map_smul' := q.property.2.1

/-- For the product norm, linear functionals on a finite restriction
are specified by their values on the coordinate vectors. -/
theorem dual_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  have he : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  calc
    L x = L (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := congrArg L he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

def combine (I : Finset Test) (L : StrongDual ℝ (↥I → ℝ)) : Test :=
  ∑ i : ↥I, L (Pi.single i 1) • i.val

theorem evaluate_combine (I : Finset Test) (L : StrongDual ℝ (↥I → ℝ)) (q : SobolevField) :
    q.val (combine I L) = L (I.restrict q.val) := by
  change evaluate q (combine I L) = _
  rw [combine,map_sum,dual_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

/-- Linearity is used on the Sobolev realization, because the ambient
product also contains nonlinear functions of the test. -/
theorem marginal_integral (hp : FieldLaw P) (I : Finset Test)
    (L : StrongDual ℝ (↥I → ℝ)) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (L x) ∂P.toMeasure.map I.restrict) =
      expectation P (fun X => g (X (combine I L))) := by
  obtain ⟨ν,hν⟩ := hp
  have hr := Finset.measurable_restrict (X := fun _ : Test => ℝ) I
  have hm : Measurable (fun x => g (L x)) := hg.comp L.continuous.measurable
  rw [integral_map hr.aemeasurable hm.aestronglyMeasurable]
  have hl : Measurable (fun X : Field => g (L (I.restrict X))) := hm.comp hr
  have he : Measurable (fun X : Field => g (X (combine I L))) :=
    hg.comp (measurable_pi_apply _)
  exact (FieldLaw.integrate hν hl).trans ((integral_congr_ae
    (ae_of_all _ fun q => congrArg g (evaluate_combine I L q).symm)).trans
    (FieldLaw.integrate hν he).symm)

theorem char_formula {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual μ L = (↑(∫ x, Real.cos (L x) ∂μ) : ℂ) +
      (↑(∫ x, Real.sin (L x) ∂μ) : ℂ) * Complex.I := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1) :
      Integrable (fun x => (f (L x) : ℂ)) μ := by
    refine Integrable.of_bound
      (Complex.continuous_ofReal.comp (hf.comp L.continuous)).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun x => ?_)
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hb (L x)
  simp only [charFunDual_apply,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rw [integral_add (hi Real.cos Real.continuous_cos Real.abs_cos_le_one)
    ((hi Real.sin Real.continuous_sin Real.abs_sin_le_one).mul_const _),
    integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]

/-- Equality on the sine and cosine of every test determines the law. -/
theorem determines (hp : FieldLaw P) (hq : FieldLaw Q)
    (h : ∀ f : Test,
      expectation P (fun X => Real.cos (X f)) = expectation Q (fun X => Real.cos (X f)) ∧
      expectation P (fun X => Real.sin (X f)) = expectation Q (fun X => Real.sin (X f))) :
    P = Q := by
  have hm (I : Finset Test) : P.toMeasure.map I.restrict = Q.toMeasure.map I.restrict := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [char_formula,char_formula,
      marginal_integral hp I L Real.continuous_cos.measurable,
      marginal_integral hp I L Real.continuous_sin.measurable,
      marginal_integral hq I L Real.continuous_cos.measurable,
      marginal_integral hq I L Real.continuous_sin.measurable,
      (h (combine I L)).1,(h (combine I L)).2]
  have hl : P.toMeasure ≤ (1:ℝ≥0) • Q.toMeasure :=
    DensityPass.le_of_finite fun I => by rw [one_smul,hm I]
  have hr : Q.toMeasure ≤ (1:ℝ≥0) • P.toMeasure :=
    DensityPass.le_of_finite fun I => by rw [one_smul,hm I]
  rw [one_smul] at hl hr
  exact ProbabilityMeasure.toMeasure_injective (le_antisymm hl hr)

end HighMass

namespace HighMass

variable {A : ℕ → State} {P Q : State}

def Modes (A : ℕ → State) : Prop :=
  ∀ f : Test, ∃ a b : ℝ,
    Tendsto (fun n => expectation (A n) (fun X => Real.cos (X f))) atTop (𝓝 a) ∧
    Tendsto (fun n => expectation (A n) (fun X => Real.sin (X f))) atTop (𝓝 b)

theorem observable (f : Test) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ y, |g y| ≤ 1) :
    ContinuousObservable (fun X => g (X f)) :=
  ⟨hg.measurable.comp (measurable_pi_apply f), ⟨1, fun X => hb (X f)⟩,
    fun _ _ hx hy hl => (hg.tendsto _).comp (hl.test hx hy f)⟩

/-- Each scalar limit is forced on every locally convergent subsequence. -/
theorem identify {σ : ℕ → ℕ} (hs : StrictMono σ) (hp : LocalWeak (A ∘ σ) P)
    {F : Field → ℝ} (hf : ContinuousObservable F)
    {a : ℝ} (ha : Tendsto (fun n => expectation (A n) F) atTop (𝓝 a)) :
    expectation P F = a :=
  tendsto_nhds_unique (hp.2.2 F hf) (ha.comp hs.tendsto_atTop)

theorem unique_limit (hm : Modes A) {σ τ : ℕ → ℕ} (hs : StrictMono σ) (ht : StrictMono τ)
    (hp : LocalWeak (A ∘ σ) P) (hq : LocalWeak (A ∘ τ) Q) : P = Q := by
  apply determines hp.1 hq.1
  intro f
  obtain ⟨a,b,ha,hb⟩ := hm f
  have hc := observable f Real.continuous_cos Real.abs_cos_le_one
  have hd := observable f Real.continuous_sin Real.abs_sin_le_one
  exact ⟨(identify hs hp hc ha).trans (identify ht hq hc ha).symm,
    (identify hs hp hd hb).trans (identify ht hq hd hb).symm⟩

/-- Use the same cluster law for every observable. The further
subsequence used to verify the scalar criterion can vary. -/
theorem convergence (hA : ∀ n, FieldLaw (A n))
    (ht : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ Q, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      LocalWeak (fun j => A (σ (ρ j))) Q)
    (hm : Modes A) : ∃ P, LocalWeak A P := by
  obtain ⟨P,τ,hτ,hp⟩ := ht id strictMono_id
  refine ⟨P,hp.1,hA,fun F hf => ?_⟩
  apply Mesh.limit
  intro σ hσ
  obtain ⟨Q,ρ,hρ,hq⟩ := ht σ hσ
  have eq := unique_limit hm hτ (hσ.comp hρ) (P := P) (Q := Q) hp hq
  subst Q
  exact ⟨ρ,hρ,hq.2.2 F hf⟩

theorem torus_integral (p : Parameters) (m : ℝ) (s n : ℕ) (f : Test)
    {g : ℝ → ℝ} (hg : Continuous g) :
    expectation (torusState {p with mass := m,field := 0} n s) (fun X => g (X f)) =
      ∫ φ, g (torusField n s φ f) ∂(torus p s n m).toMeasure := by
  have hf : Measurable (fun X : Field => g (X f)) := hg.measurable.comp (measurable_pi_apply f)
  rw [expectation,torusState,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField n s).aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The margin of one above the auxiliary mass gives a common open
interval on each sufficiently large dyadic side. -/
theorem interval {p : Parameters} (h : Inputs.SmoothModes p) :
    ∃ u v : ℝ, u < v ∧ ∀ᶠ j in atTop, ∀ m ∈ Set.Ioo u v,
      Modes (fun n => torusState {p with mass := m,field := 0} n (refIndex j)) := by
  obtain ⟨u,A,c,hA,hc,ht⟩ := h
  have hg : Tendsto (fun j => A * Real.exp (-c * side (refIndex j))) atTop (𝓝 0) := by
    have hz := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (ref_tendsto.const_mul_atTop hc))
    simpa only [neg_mul,Function.comp_def,Pi.neg_apply,mul_zero] using hz.const_mul A
  refine ⟨u+1,u+2,by linarith,?_⟩
  filter_upwards [ht,hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j ht' hj
  intro m hm f
  have side_bound (s) (hs : refIndex j ≤ s) : A * Real.exp (-c * side s) ≤ (m-u)/2 := by
    have hl : (side (refIndex j) : ℝ) ≤ side s := by
      exact_mod_cast (show side (refIndex j) ≤ side s by unfold side; omega)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl
      (neg_nonpos.mpr hc.le))) hA).trans (hj.le.trans (by linarith only [hm.1]))
  obtain ⟨a,b,ha,hb⟩ := ht' m hm side_bound f
  refine ⟨a,b,ha.congr' (Eventually.of_forall fun n => ?_),
    hb.congr' (Eventually.of_forall fun n => ?_)⟩
  · exact (torus_integral p m _ n f Real.continuous_cos).symm
  · exact (torus_integral p m _ n f Real.continuous_sin).symm

end HighMass

namespace ReferencePair
variable {p : Parameters}

/-- The separate tightness obligation gives a cluster law along every
mesh subsequence, for each real mass and fixed side. -/
def SubsequenceLimits (p : Parameters) : Prop :=
  ∀ (m : ℝ) (s : ℕ) (σ : ℕ → ℕ), StrictMono σ → ∃ Q, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
    LocalWeak (fun j => torusState {p with mass := m,field := 0} (σ (ρ j)) s) Q

theorem SubsequenceLimits.precompact (h : SubsequenceLimits p) : Precompact p := by
  intro m s
  obtain ⟨Q,ρ,hρ,hQ⟩ := h m s id strictMono_id
  exact ⟨ρ,Q,hρ,hQ⟩

theorem large_mass (pw : Inputs.SmoothModes p) (tight : SubsequenceLimits p) : LargeMass p := by
  obtain ⟨u,v,huv,h⟩ := HighMass.interval pw
  filter_upwards [h] with j hj
  refine ⟨u,v,huv,fun m hm => ?_⟩
  exact HighMass.convergence (fun _ => Evaluation.torus_law _ _ _)
    (tight m (refIndex j)) (hj m hm)

/-- Apply the existing analytic continuation after proving the
high-mass interval from characteristic functionals. -/
theorem zero_field_of_modes (h : Bound p) (pw : Inputs.SmoothModes p)
    (tight : SubsequenceLimits p) : Converges p :=
  zero_field h tight.precompact (large_mass pw tight)

end ReferencePair

/-- The fixed-side smooth characteristic input also supplies the
spatial-mean input used in the independent susceptibility argument. -/
theorem Inputs.SmoothModes.constant_modes {p : Parameters} (pw : Inputs.SmoothModes p) :
    Inputs.ConstantModes p := by
  obtain ⟨u,A,c,hA,hc,h⟩ := pw
  refine ⟨u,A,c,hA,hc,?_⟩
  filter_upwards [h] with j h'
  intro m hm hj t
  obtain ⟨a,_,ha,_⟩ := h' m hm hj (t • PeriodTest.normalized (refIndex j))
  refine ⟨a,ha.congr' (Eventually.of_forall fun n => ?_)⟩
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [(Evaluation.torus_atomic n (refIndex j) φ).local.2.1,PeriodTest.recover]

end QuarticField
end
