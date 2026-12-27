-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.WeakTilt
public import QuarticField.Tail
public import QuarticField.OrderLimit
public import QuarticField.PairConsequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology

namespace QuarticField.SmearLimit

variable {P : ℕ → State} {Q : State} {D : Field → ℝ} {B : ℝ} {f g : Test}

/-- A bound on the actual fourth moment, including its finiteness. -/
def FourthAt (Q : State) (f : Test) (B : ℝ) : Prop :=
  Integrable (fun X => X f ^ 4) Q.toMeasure ∧ (∫ X, X f ^ 4 ∂Q.toMeasure) ≤ B

/-- Both the bound and the first index where it holds may depend on the test. -/
def Fourth (P : ℕ → State) (f : Test) : Prop :=
  ∃ B : ℝ, ∀ᶠ n in atTop, FourthAt (P n) f B

theorem local_eval (f : Test) : Weak.Local (fun X => X f) :=
  ⟨measurable_pi_apply f, fun _ _ hx hy hl => hl.test hx hy f⟩

theorem local_product (f g : Test) : Weak.Local (fun X => X f * X g) :=
  ⟨(measurable_pi_apply f).mul (measurable_pi_apply g),
    fun _ _ hx hy hl => (hl.test hx hy f).mul (hl.test hx hy g)⟩

theorem fourth_limit (h : LocalWeak P Q) (hb : ∀ᶠ n in atTop, FourthAt (P n) f B) :
    FourthAt Q f B :=
  Weak.moment_limit h (D := fun X => X f ^ 4)
    ⟨(measurable_pi_apply f).pow_const 4, fun _ _ hx hy hl => (hl.test hx hy f).pow 4⟩
    (fun _ => by positivity) hb

theorem square_bound {U : Field → ℝ} (hd : Measurable D)
    (hi : Integrable U Q.toMeasure) (hb : (∫ X, U X ∂Q.toMeasure) ≤ B)
    (hle : ∀ X, D X ^ 2 ≤ U X) :
    Integrable (fun X => D X ^ 2) Q.toMeasure ∧ (∫ X, D X ^ 2 ∂Q.toMeasure) ≤ B := by
  have hj : Integrable (fun X => D X ^ 2) Q.toMeasure := by
    refine hi.mono' (hd.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle X
  exact ⟨hj,(integral_mono hj hi hle).trans hb⟩

theorem from_square (hd : Measurable D) (hi : Integrable (fun X => D X ^ 2) Q.toMeasure) :
    Integrable D Q.toMeasure :=
  ((memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mpr hi).integrable (by norm_num)

/-- Apply the nonnegative moment theorem to one part of a signed
observable. The part need only have its square dominated by the original. -/
theorem part (h : LocalWeak P Q) {U : Field → ℝ} (hu : Weak.Local U)
    (hn : ∀ X, 0 ≤ U X) (hle : ∀ X, U X ^ 2 ≤ D X ^ 2)
    (hb : ∀ᶠ n in atTop, Integrable (fun X => D X ^ 2) (P n).toMeasure ∧
      (∫ X, D X ^ 2 ∂(P n).toMeasure) ≤ B) :
    Integrable U Q.toMeasure ∧ (∀ᶠ n in atTop, Integrable U (P n).toMeasure) ∧
      Tendsto (fun n => expectation (P n) U) atTop (𝓝 (expectation Q U)) := by
  have ht := hb.mono fun n hh => square_bound (Q := P n) hu.1 hh.1 hh.2 hle
  have hs : Weak.Local (fun X => U X ^ 2) :=
    ⟨hu.1.pow_const 2,fun _ _ hx hy hl => (hu.2 _ _ hx hy hl).pow 2⟩
  have hi := (Weak.moment_limit h hs (fun _ => sq_nonneg _) ht).1
  refine ⟨from_square hu.1 hi, ht.mono fun _ hh => from_square hu.1 hh.1, ?_⟩
  have hone : ContinuousObservable (fun _ => 1) :=
    ⟨measurable_const,⟨1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩,fun _ _ _ _ _ => tendsto_const_nhds⟩
  simpa only [expectation,mul_one] using Weak.moments h hu hn ht hone

/-- Signed local observables with uniformly bounded second moments.
Splitting the observable keeps the smooth smear itself unchanged. -/
theorem signed (h : LocalWeak P Q) (hd : Weak.Local D)
    (hb : ∀ᶠ n in atTop, Integrable (fun X => D X ^ 2) (P n).toMeasure ∧
      (∫ X, D X ^ 2 ∂(P n).toMeasure) ≤ B) :
    Integrable D Q.toMeasure ∧
    Tendsto (fun n => expectation (P n) D) atTop (𝓝 (expectation Q D)) := by
  let u := fun X => max (D X) 0
  let v := fun X => max (-D X) 0
  have hu : Weak.Local u := ⟨hd.1.max measurable_const, fun _ _ hx hy hl =>
    (hd.2 _ _ hx hy hl).max tendsto_const_nhds⟩
  have hv : Weak.Local v := ⟨hd.1.neg.max measurable_const, fun _ _ hx hy hl =>
    (hd.2 _ _ hx hy hl).neg.max tendsto_const_nhds⟩
  have hsq (x : ℝ) : max x 0 ^ 2 ≤ x ^ 2 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx,zero_pow (by decide)]; exact sq_nonneg _
    · rw [max_eq_left hx]
  obtain ⟨iu,eu,tu⟩ := part h hu (fun _ => le_max_right _ _) (fun X => hsq (D X)) hb
  obtain ⟨iv,ev,tv⟩ := part h hv (fun _ => le_max_right _ _)
    (fun X => (hsq (-D X)).trans_eq (neg_sq _)) hb
  have he : D = fun X => u X - v X := by
    funext X
    unfold u v
    rcases le_total (D X) 0 with hx | hx
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
  have eq (S : State) (i : Integrable u S.toMeasure) (j : Integrable v S.toMeasure) :
      expectation S D = expectation S u - expectation S v := by
    rw [he]; exact integral_sub i j
  refine ⟨by rw [he]; exact iu.sub' iv, ?_⟩
  rw [eq Q iu iv]
  exact (tu.sub tv).congr' ((eu.and ev).mono fun n hn => (eq _ hn.1 hn.2).symm)

theorem FourthAt.second (hf : FourthAt Q f B) :
    Integrable (fun X => X f ^ 2) Q.toMeasure ∧ (∫ X, X f ^ 2 ∂Q.toMeasure) ≤ B+1 := by
  refine square_bound (U := fun X => X f ^ 4 + 1) (measurable_pi_apply f)
    (hf.1.add (integrable_const 1)) ?_ ?_
  · rw [integral_add hf.1 (integrable_const _),integral_const,probReal_univ,one_smul]
    exact add_le_add hf.2 le_rfl
  · intro X
    nlinarith only [sq_nonneg (X f ^ 2 - 1), sq_nonneg (X f)]

theorem FourthAt.product {C : ℝ} (hf : FourthAt Q f B) (hg : FourthAt Q g C) :
    Integrable (fun X => (X f * X g) ^ 2) Q.toMeasure ∧
      (∫ X, (X f * X g) ^ 2 ∂Q.toMeasure) ≤ B+C := by
  refine square_bound (U := fun X => X f ^ 4 + X g ^ 4) (local_product f g).1
    (hf.1.add hg.1) ?_ ?_
  · rw [integral_add hf.1 hg.1]; exact add_le_add hf.2 hg.2
  · intro X
    nlinarith only [sq_nonneg (X f ^ 2 - X g ^ 2),sq_nonneg (X f * X g)]

theorem first (h : LocalWeak P Q) (hf : Fourth P f) :
    Integrable (fun X => X f) Q.toMeasure ∧
      Tendsto (fun n => ∫ X, X f ∂(P n).toMeasure) atTop (𝓝 (∫ X, X f ∂Q.toMeasure)) := by
  obtain ⟨B,hB⟩ := hf
  exact signed h (local_eval f) (hB.mono fun _ hn => hn.second)

theorem mixed (h : LocalWeak P Q) (hf : Fourth P f) (hg : Fourth P g) :
    Integrable (fun X => X f * X g) Q.toMeasure ∧
      Tendsto (fun n => ∫ X, X f * X g ∂(P n).toMeasure) atTop
        (𝓝 (∫ X, X f * X g ∂Q.toMeasure)) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact signed h (local_product f g) ((hB.and hC).mono fun _ hn => hn.1.product hn.2)

theorem pair_limit (h : LocalWeak P Q) (hf : Fourth P f) (g : Test) (z : Space)
    (hg : Fourth P (translateTest z g)) :
    Integrable (fun X => X f * X (translateTest z g)) Q.toMeasure ∧
      Tendsto (fun n => pair (P n) f g z) atTop (𝓝 (pair Q f g z)) :=
  mixed h hf hg

/-! The mesh index n tends to infinity at each fixed side index j.
No estimate below requires choosing a mesh cutoff uniformly in j. -/

def FinitePower (a : ℕ → ℕ → Test → Test → Space → ℝ) : Prop :=
  ∀ f g, UnitSmear f → UnitSmear g →
    ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 0 < R ∧ ∀ z : Space, R ≤ ‖z‖ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        c / (‖z‖ * Real.sqrt ‖z‖) ≤ a j n f g z + ε ∧
        a j n f g z ≤ C / ‖z‖ + ε

/-- A vanishing finite-side error may be followed by an independent
mesh error at each fixed side. The constants are uniform in z. -/
theorem finite_power_of_errors {a : ℕ → ℕ → Test → Test → Space → ℝ}
    (h : ∀ f g, UnitSmear f → UnitSmear g →
      ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 0 < R ∧ ∀ z : Space, R ≤ ‖z‖ →
        ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
          ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
            c / (‖z‖ * Real.sqrt ‖z‖) - e j - d n ≤ a j n f g z ∧
            a j n f g z ≤ C / ‖z‖ + e j + d n) :
    FinitePower a := by
  intro f g hf hg
  obtain ⟨c,C,R,hc,hC,hR,ht⟩ := h f g hf hg
  refine ⟨c,C,R,hc,hC,hR,fun z hz ε he => ?_⟩
  obtain ⟨e,he',hb⟩ := ht z hz
  filter_upwards [hb,he'.eventually (gt_mem_nhds (half_pos he))] with j hj hj'
  obtain ⟨d,hd,ha⟩ := hj
  filter_upwards [ha,hd.eventually (gt_mem_nhds (half_pos he))] with n hn hn'
  constructor <;> linarith only [hn.1,hn.2,hj',hn']

variable {T : ℕ → State} {A : ℕ → ℕ → State}
  {a : ℕ → ℕ → Test → Test → Space → ℝ}

/-- Transfer from finite mixed moments. Only the outer limit needs a
fourth moment here, since the inner moment convergence is supplied separately. -/
theorem decay_of_inner (ht : LocalWeak T Q) (h4 : ∀ f, Fourth T f)
    (hm : ∀ f : Test, ∀ᶠ j in atTop, (∫ X, X f ∂(T j).toMeasure) = 0)
    (hp : ∀ f g, UnitSmear f → UnitSmear g → ∀ z, ∀ᶠ j in atTop,
      Tendsto (fun n => a j n f g z) atTop (𝓝 (pair (T j) f g z)))
    (hn : ∀ f g, UnitSmear f → UnitSmear g → ∀ z, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      0 ≤ a j n f g z) (hb : FinitePower a) :
    CriticalDecay Q := by
  constructor
  · intro f
    obtain ⟨hi,hl⟩ := first ht (h4 f)
    rw [zero_mul]
    exact ⟨hi,tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds (hm f)⟩
  intro f g hf hg
  have hout (z) := pair_limit ht (h4 f) g z (h4 (translateTest z g))
  have hin := hp f g hf hg
  have hpos (z) : 0 ≤ pair Q f g z := by
    refine ge_of_tendsto (hout z).2 ?_
    filter_upwards [hin z,hn f g hf hg z] with j hj hj'
    exact ge_of_tendsto hj hj'
  have hpower : PowerBounds (pair Q f g) := by
    obtain ⟨c,C,R,hc,hC,hR,h⟩ := hb f g hf hg
    refine ⟨c,C,R,hc,hC,hR,fun z hz => ?_⟩
    constructor
    · refine le_of_forall_pos_le_add fun ε he => ge_of_tendsto ((hout z).2.add_const ε) ?_
      filter_upwards [hin z,h z hz ε he] with j hj hj'
      exact ge_of_tendsto (hj.add_const ε) (hj'.mono fun _ h' => h'.1)
    · refine le_of_forall_pos_le_add fun ε he => le_of_tendsto (hout z).2 ?_
      filter_upwards [hin z,h z hz ε he] with j hj hj'
      exact le_of_tendsto hj (hj'.mono fun _ h' => h'.2)
  exact ⟨fun z => (hout z).1,hpower,hpos,hpower.divergent⟩

def UniformFourth (A : ℕ → ℕ → State) : Prop :=
  ∀ f, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in atTop, FourthAt (A j n) f B

theorem reference_fourth (hw : ∀ᶠ j in atTop, LocalWeak (A j) (T j))
    (h4 : UniformFourth A) (f : Test) : Fourth T f := by
  obtain ⟨B,hB⟩ := h4 f
  refine ⟨B,?_⟩
  filter_upwards [hw,hB] with j hj hj'
  exact fourth_limit hj hj'

/-- Two local weak limits with a single fourth moment bound for each
fixed smear. The finite probabilities may be any field laws. -/
theorem nested (hw : ∀ᶠ j in atTop, LocalWeak (A j) (T j)) (ht : LocalWeak T Q)
    (h4 : UniformFourth A)
    (hm : ∀ f : Test, ∀ᶠ j in atTop, ∀ᶠ n in atTop, (∫ X, X f ∂(A j n).toMeasure) = 0)
    (hn : ∀ f g, UnitSmear f → UnitSmear g → ∀ z, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      0 ≤ pair (A j n) f g z)
    (hb : FinitePower (fun j n => pair (A j n))) : CriticalDecay Q := by
  refine decay_of_inner ht (reference_fourth hw h4) ?_ ?_ hn hb
  · intro f
    obtain ⟨B,hB⟩ := h4 f
    filter_upwards [hw,hB,hm f] with j hj hj' hz
    exact tendsto_nhds_unique_of_eventuallyEq (first hj ⟨B,hj'⟩).2 tendsto_const_nhds hz
  · intro f g _ _ z
    obtain ⟨B,hB⟩ := h4 f
    obtain ⟨C,hC⟩ := h4 (translateTest z g)
    filter_upwards [hw,hB,hC] with j hj h1 h2
    exact (pair_limit hj ⟨B,h1⟩ g z ⟨C,h2⟩).2

/-! Finite tori. Sign symmetry and association already give the zero
first moment and the nonnegative mixed moment, at every mesh. -/

open Inputs LatticeGibbs.Quartic
variable {p : Parameters} {n s : ℕ} {S : State}

theorem finite_sum (n s : ℕ) (f : Test) :
    ∃ E : Finset Site, ∀ φ : Torus n s → ℝ, torusField n s φ f =
      mesh n^3 * ∑ z ∈ E, f (point n z) * φ (Critical.wrap n s z) := by
  obtain ⟨E,hE⟩ := Evaluation.sites_finite n
    (show IsCompact (tsupport f) from f.hasCompactSupport)
  refine ⟨E,fun φ => ?_⟩
  rw [torusField,tsum_eq_sum (s := E) (fun z hz => ?_)]
  · rfl
  have h : f (point n z) = 0 := by_contra fun hn => hz (hE z (subset_tsupport _ hn))
  rw [h,zero_mul]

theorem torus_mono (n s : ℕ) (hf : ∀ x, 0 ≤ f x) :
    Monotone (fun φ => torusField n s φ f) := by
  obtain ⟨E,hE⟩ := finite_sum n s f
  intro φ ψ h
  change torusField n s φ f ≤ torusField n s ψ f
  rw [hE,hE]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (h _) (hf _)) (pow_pos (mesh_pos n) _).le

theorem torus_integrable (p : Parameters) (n s : ℕ) (f : Test) (k : ℕ) :
    Integrable (fun φ => torusField n s φ f ^ k) (periodic p n s).toMeasure := by
  obtain ⟨E,hE⟩ := finite_sum n s f
  let poly : MvPolynomial (Torus n s) ℝ := MvPolynomial.C (mesh n ^ 3) *
    ∑ z ∈ E, MvPolynomial.C (f (point n z)) * MvPolynomial.X (Critical.wrap n s z)
  convert integrable_eval (interaction n adj) (fun _ => mesh n^3 * p.field + 0)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n^3)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) (poly ^ k) using 1
  · funext φ
    simp only [hE,poly,map_pow,map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X]
  · rfl

theorem torus_fourth_iff (p : Parameters) (n s : ℕ) (f : Test) (B : ℝ) :
    FourthAt (torusState p n s) f B ↔
      (∫ φ, torusField n s φ f ^ 4 ∂(periodic p n s).toMeasure) ≤ B := by
  have hm : Measurable (fun X : Field => X f ^ 4) := (measurable_pi_apply f).pow_const 4
  rw [FourthAt,torusState,ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable (measurable_torusField _ _).aemeasurable,
    integral_map (measurable_torusField _ _).aemeasurable hm.aestronglyMeasurable]
  exact and_iff_right (torus_integrable p n s f 4)

theorem torus_zero (h0 : p.field = 0) (n s : ℕ) :
    (periodic p n s).toMeasure = Cut.volumeLaw (interaction n adj) 0
      (mesh n) p.coupling (p.bare n) := by
  have hz : (fun _ : Torus n s => mesh n ^ 3 * p.field + 0) = 0 := by ext; simp [h0]
  unfold periodic law
  rw [coe_gibbsLaw,hz]
  rfl

theorem zero_integral (h0 : p.field = 0) (n s : ℕ) (f : Test) :
    (∫ φ, torusField n s φ f ∂(periodic p n s).toMeasure) = 0 := by
  have he (φ : Torus n s → ℝ) : torusField n s (-φ) f = -torusField n s φ f := by
    simp only [torusField,Pi.neg_apply,mul_neg,tsum_neg]
  have h := Cut.flip_expect (interaction n adj) 0 (p.bare n) (mesh_pos n) p.positive
    (fun φ => torusField n s φ f)
  simp only [neg_zero,he,integral_neg] at h
  rw [torus_zero h0]
  linarith only [h]

theorem zero_mean (h0 : p.field = 0) (n s : ℕ) :
    HasMean (torusState p n s) 0 := by
  intro f
  have hm := measurable_pi_apply (X := fun _ : Test => ℝ) f
  rw [torusState,ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable (measurable_torusField _ _).aemeasurable,
    integral_map (measurable_torusField _ _).aemeasurable hm.aestronglyMeasurable,zero_mul]
  refine ⟨?_,zero_integral h0 n s f⟩
  simpa only [pow_one,Function.comp_def] using torus_integrable p n s f 1

theorem torus_nonnegative (h0 : p.field = 0) (n s : ℕ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ φ, torusField n s φ f * torusField n s φ g ∂(periodic p n s).toMeasure := by
  have rel : Association.Related (periodic p n s).toMeasure (periodic p n s).toMeasure := by
    rw [torus_zero h0]
    exact Association.uncut (J := interaction n adj) (r := fun _ => diagonal p n)
      (l := fun _ => p.coupling * mesh n^3) (Cut.bonds_nonneg n)
      (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) _)) (le_refl 0)
  have hm (u : Test) : Measurable (fun φ => torusField n s φ u) :=
    (measurable_pi_apply u).comp (measurable_torusField n s)
  have h2 (u : Test) : MemLp (fun φ => torusField n s φ u) 2 (periodic p n s).toMeasure :=
    (memLp_two_iff_integrable_sq (hm u).aestronglyMeasurable).mpr (torus_integrable p n s u 2)
  have h := rel.fkg (hm f) (hm g) (torus_mono n s hf) (torus_mono n s hg)
    ((h2 f).integrable (by norm_num)) ((h2 g).integrable (by norm_num))
    ((h2 f).integrable_mul (h2 g))
  rwa [zero_integral h0 n s f,zero_mul] at h

/-- This is the finite, bare-critical quantity to which the lattice
smear bounds apply. Both factors use the same field realization. -/
def latticePair (p : Parameters) (s n : ℕ) (f g : Test) (z : Space) :=
  ∫ φ, torusField n s φ f * torusField n s φ (translateTest z g) ∂Critical.critLaw p n s

theorem lattice_nonnegative (p : Parameters) (s n : ℕ)
    (hf : UnitSmear f) (hg : UnitSmear g) (z : Space) :
    0 ≤ latticePair p s n f g z := by
  rw [latticePair,← Critical.periodic_eq]
  exact torus_nonnegative (p := {p with mass := adjusted p n, field := 0}) rfl n s hf.1
    (g := translateTest z g) (fun x => hg.1 (x + -z))

theorem fixed_eq (h0 : p.field = 0) (s n : ℕ) :
    PeriodicMass.torus p s n p.mass = periodic p n s := by
  rw [PeriodicMass.torus,show ({p with mass := p.mass, field := 0} : Parameters) = p by rw [← h0]]

/-- At one fixed side the fourth moments are needed at the fixed
physical mass only. Change the mass in the mixed moment by the L²
density comparison before passing to the infinite-volume limit. -/
theorem lattice_limit (h0 : p.field = 0) (ht : Reference p s S)
    (hd : PeriodicMass.diagonalBound p s p.mass)
    (hm : Tendsto (adjusted p) atTop (𝓝 p.mass)) (f g : Test) (z : Space)
    (hf : Fourth (fun n => torusState p n s) f)
    (hg : Fourth (fun n => torusState p n s) (translateTest z g)) :
    Tendsto (fun n => latticePair p s n f g z) atTop (𝓝 (pair S f g z)) := by
  let D := fun X : Field => X f * X (translateTest z g)
  let G := fun n φ => D (torusField n s φ)
  have hD : Measurable D := (local_product f (translateTest z g)).1
  have hl := (pair_limit ht.2 hf g z hg).2
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  have hmove := PeriodicMass.move hd hm G (C := B+C) (by
    filter_upwards [hB,hC] with n hn hn'
    rw [fixed_eq h0]
    obtain ⟨hi,hb⟩ := hn.product hn'
    have hsq : Measurable (fun X => D X ^ 2) := hD.pow_const 2
    rw [torusState, ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hsq.aestronglyMeasurable (measurable_torusField n s).aemeasurable] at hi
    rw [torusState, ProbabilityMeasure.toMeasure_map, integral_map
      (measurable_torusField n s).aemeasurable hsq.aestronglyMeasurable] at hb
    exact ⟨(memLp_two_iff_integrable_sq
      (hD.comp (measurable_torusField n s)).aestronglyMeasurable).mpr hi,hb⟩)
  have he (n) : pair (torusState p n s) f g z =
      ∫ φ, G n φ ∂(PeriodicMass.torus p s n p.mass).toMeasure := by
    rw [fixed_eq h0,pair,torusState,ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_torusField n s).aemeasurable hD.aestronglyMeasurable]
  have h := hmove.add hl
  simp only [he,sub_add_cancel,zero_add,Critical.periodic_eq] at h
  exact h

variable {sides : ℕ → ℕ}

/-- Mesh cutoffs may depend on the side. The outer fourth moment is
a bound on reference laws alone. -/
theorem decay_of_references (h0 : p.field = 0)
    (hm : Tendsto (adjusted p) atTop (𝓝 p.mass))
    (hd : ∀ᶠ j in atTop, PeriodicMass.diagonalBound p (sides j) p.mass)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) (ht : LocalWeak T Q)
    (hi : ∀ f, ∀ᶠ j in atTop, Fourth (fun n => torusState p n (sides j)) f)
    (ho : ∀ f, Fourth T f)
    (hb : FinitePower (fun j => latticePair p (sides j))) : CriticalDecay Q := by
  refine decay_of_inner ht ho ?_ ?_ ?_ hb
  · intro f
    filter_upwards [href, hi f] with j hj hj'
    refine tendsto_nhds_unique_of_eventuallyEq (first hj.2 hj').2 tendsto_const_nhds ?_
    exact Eventually.of_forall fun n => ((zero_mean h0 n (sides j) f).2.trans (zero_mul _))
  · intro f g _ _ z
    filter_upwards [href, hd, hi f, hi (translateTest z g)] with j hj hj' hf hg
    exact lattice_limit h0 hj hj' hm f g z hf hg
  · intro f g hf hg z
    exact Eventually.of_forall fun j => Eventually.of_forall fun n =>
      lattice_nonnegative p (sides j) n hf hg z

/-- The only numerical fourth moment input in this version is an
estimate on the finite tori at fixed mass. -/
def FiniteFourth (p : Parameters) (sides : ℕ → ℕ) : Prop :=
  ∀ f : Test, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    (∫ φ, torusField n (sides j) φ f ^ 4 ∂(periodic p n (sides j)).toMeasure) ≤ B

theorem uniform_of_finite (h4 : FiniteFourth p sides) :
    UniformFourth (fun j n => torusState p n (sides j)) := by
  intro f
  obtain ⟨B,hB⟩ := h4 f
  refine ⟨B,?_⟩
  filter_upwards [hB] with j hj
  filter_upwards [hj] with n hn
  exact (torus_fourth_iff _ _ _ _ _).mpr hn

/-- Critical decay via the two limits of Section 7. The power estimate
is for the bare-critical smears. The fourth moment estimate is for the
fixed-mass smears and is passed through both limits. -/
theorem critical_decay (h0 : p.field = 0) (hc : p.mass = criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (spin : PairInequalities) (bd : ReferencePair.Bound p)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) (ht : LocalWeak T Q)
    (h4 : FiniteFourth p sides)
    (hb : FinitePower (fun j => latticePair p (sides j))) : CriticalDecay Q := by
  rw [← hc] at hm
  have hu := uniform_of_finite h4
  have ho := reference_fourth (href.mono fun _ hj => hj.2) hu
  refine decay_of_references h0 hm (Eventually.of_forall fun j =>
    bd.diagonal spin p.mass (sides j)) href ht ?_ ho hb
  intro f
  obtain ⟨B,hB⟩ := hu f
  exact hB.mono fun _ hj => ⟨B,hj⟩

/-! Uniform fourth moments may also be supplied only
after taking the mesh limit. The chart estimates at each fixed side
need not have a common constant. -/

theorem fourth_exp (x : ℝ) : x ^ 4 ≤ 256 * (Real.exp x + Real.exp (-x)) := by
  have aux {y : ℝ} (hy : 0 ≤ y) : y ^ 4 ≤ 256 * Real.exp y := by
    have he : y/4 ≤ Real.exp (y/4) := by linarith only [Real.add_one_le_exp (y/4)]
    have h := pow_le_pow_left₀ (by positivity) he 4
    have eq : Real.exp (y/4) ^ 4 = Real.exp y := by
      rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,sq,sq,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [eq] at h
    linarith only [h]
  rcases le_total 0 x with hx | hx
  · linarith only [aux hx,Real.exp_pos (-x)]
  · have h := aux (neg_nonneg.mpr hx)
    rw [show (-x)^4 = x^4 by ring] at h
    linarith only [h,Real.exp_pos x]

theorem fourth_of_chart (h0 : p.field = 0) (h : ChartMoments p)
    (hf : tsupport f ⊆ chart s) : Fourth (fun n => torusState p n s) f := by
  obtain ⟨B,hB⟩ := h p.mass s f hf
  refine ⟨256 * (B+B),?_⟩
  filter_upwards [hB] with n hn
  dsimp only at hn
  rw [fixed_eq h0] at hn
  obtain ⟨hi,hj,hu,hv⟩ := hn
  apply (torus_fourth_iff p n s f _).mpr
  let G := fun φ => torusField n s φ f
  have hi' : Integrable (fun φ => 256 * (Real.exp (G φ) + Real.exp (-G φ)))
      (periodic p n s).toMeasure := (hi.add hj).const_mul _
  refine (integral_mono (torus_integrable p n s f 4) hi' (fun φ => fourth_exp (G φ))).trans ?_
  rw [integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num)

theorem chart_eventually (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (f : Test) : ∀ᶠ j in atTop, tsupport f ⊆ chart (sides j) := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from f.hasCompactSupport).isBounded.subset_closedBall 0
  filter_upwards [hs.eventually (eventually_gt_atTop (2*r))] with j hj
  exact hr.trans (Metric.closedBall_subset_ball (by linarith only [hj]))

/-- The Section 7 argument with side-dependent lattice moment constants
and a uniform fourth moment only on the continuum reference sequence.
For the dyadic side indices, use Threshold.ref_tendsto. -/
theorem critical_decay_of_chart (h0 : p.field = 0) (hc : p.mass = criticalMass p)
    (hm : Tendsto (adjusted p) atTop (𝓝 (criticalMass p)))
    (spin : PairInequalities) (bd : ReferencePair.Bound p)
    (hs : Tendsto (fun j => (side (sides j) : ℝ)) atTop atTop)
    (href : ∀ᶠ j in atTop, Reference p (sides j) (T j)) (ht : LocalWeak T Q)
    (chartMoments : ChartMoments p) (ho : ∀ f, Fourth T f)
    (hb : FinitePower (fun j => latticePair p (sides j))) : CriticalDecay Q := by
  rw [← hc] at hm
  exact decay_of_references h0 hm (Eventually.of_forall fun j =>
    bd.diagonal spin p.mass (sides j)) href ht
    (fun f => (chart_eventually hs f).mono fun _ hj => fourth_of_chart h0 chartMoments hj) ho hb

end QuarticField.SmearLimit
end
