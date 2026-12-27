-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Dependencies: Mathlib v4.37.1 and QuarticField.Boundary, which imports
-- Fields, Model and Finite. From them only Space, Test, Field, State,
-- regionTests, FieldLaw, surfaceMeasure and Approximates are used, in the last section.
public import QuarticField.Definitions
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace QuarticField.SharpEnergy

/-! ## Signed weights as differences of finite measures -/

/-- A signed weight, given as a difference of two finite positive measures.
The two parts may overlap. `eval_congr` below shows that integrals depend
only on the difference. -/
structure Weight (X : Type*) [MeasurableSpace X] where
  pos : Measure X
  neg : Measure X
  finite_pos : IsFiniteMeasure pos
  finite_neg : IsFiniteMeasure neg

namespace Weight
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

instance (w : Weight X) : IsFiniteMeasure w.pos := w.finite_pos
instance (w : Weight X) : IsFiniteMeasure w.neg := w.finite_neg

/-- The sum of the two parts. It dominates the total variation. -/
def total (w : Weight X) : Measure X := w.pos + w.neg

instance (w : Weight X) : IsFiniteMeasure w.total := by
  unfold total
  infer_instance

/-- Integral against the signed weight. -/
def eval (w : Weight X) (f : X → ℝ) : ℝ := (∫ x, f x ∂w.pos) - ∫ x, f x ∂w.neg

/-- The difference of two signed weights. -/
def sub (v w : Weight X) : Weight X :=
  ⟨v.pos + w.neg, v.neg + w.pos, inferInstance, inferInstance⟩

/-- The product of two signed weights, with the signs multiplied out. -/
def prod (v : Weight X) (w : Weight Y) : Weight (X × Y) :=
  ⟨v.pos.prod w.pos + v.neg.prod w.neg, v.pos.prod w.neg + v.neg.prod w.pos,
    inferInstance, inferInstance⟩

/-- The quadratic kernel energy of a signed weight. -/
def energy (K : X × X → ℝ) (w : Weight X) : ℝ := (w.prod w).eval K

/-- A positive measure as a weight. -/
def positive (μ : Measure X) [IsFiniteMeasure μ] : Weight X :=
  ⟨μ, 0, inferInstance, inferInstance⟩

theorem total_positive (μ : Measure X) [IsFiniteMeasure μ] : (positive μ).total = μ :=
  add_zero μ

theorem eval_positive (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    (positive μ).eval f = ∫ x, f x ∂μ := by simp [eval, positive]

theorem energy_positive (K : X × X → ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    (positive μ).energy K = ∫ p, K p ∂μ.prod μ := by
  simp [energy, eval, prod, positive]

/-- The energy depends only on the signed measure, not on the chosen parts. -/
theorem energy_congr {K : X × X → ℝ} {v w : Weight X} (h : v.pos + w.neg = w.pos + v.neg)
    (hK : Integrable K ((v.total + w.total).prod (v.total + w.total))) :
    v.energy K = w.energy K := by
  have le1 : v.pos ≤ v.total + w.total := Measure.le_add_right (Measure.le_add_right le_rfl)
  have le2 : v.neg ≤ v.total + w.total := Measure.le_add_right (Measure.le_add_left le_rfl)
  have le3 : w.pos ≤ v.total + w.total := Measure.le_add_left (Measure.le_add_right le_rfl)
  have le4 : w.neg ≤ v.total + w.total := Measure.le_add_left (Measure.le_add_left le_rfl)
  have int {μ ν : Measure X} [SFinite μ] [SFinite ν] (h1 : μ ≤ v.total + w.total)
      (h2 : ν ≤ v.total + w.total) : Integrable K (μ.prod ν) :=
    hK.mono_measure (Measure.prod_mono h1 h2)
  have first (ν : Measure X) [IsFiniteMeasure ν] (h1 : ν ≤ v.total + w.total) :
      (∫ p, K p ∂v.pos.prod ν) + ∫ p, K p ∂w.neg.prod ν =
        (∫ p, K p ∂w.pos.prod ν) + ∫ p, K p ∂v.neg.prod ν := by
    rw [← integral_add_measure (int le1 h1) (int le4 h1),
      ← integral_add_measure (int le3 h1) (int le2 h1), ← Measure.add_prod,
      ← Measure.add_prod, h]
  have second (μ : Measure X) [IsFiniteMeasure μ] (h1 : μ ≤ v.total + w.total) :
      (∫ p, K p ∂μ.prod v.pos) + ∫ p, K p ∂μ.prod w.neg =
        (∫ p, K p ∂μ.prod w.pos) + ∫ p, K p ∂μ.prod v.neg := by
    rw [← integral_add_measure (int h1 le1) (int h1 le4),
      ← integral_add_measure (int h1 le3) (int h1 le2), ← Measure.prod_add,
      ← Measure.prod_add, h]
  unfold energy eval prod
  rw [integral_add_measure (int le1 le1) (int le2 le2),
    integral_add_measure (int le1 le2) (int le2 le1),
    integral_add_measure (int le3 le3) (int le4 le4),
    integral_add_measure (int le3 le4) (int le4 le3)]
  linarith [first v.pos le1, first v.neg le2, second w.pos le3, second w.neg le4]

/-- The four integrals in the quadratic energy. -/
theorem energy_eq {K : X × X → ℝ} {w : Weight X} (h : Integrable K (w.total.prod w.total)) :
    w.energy K = (∫ p, K p ∂w.pos.prod w.pos) - (∫ p, K p ∂w.pos.prod w.neg) -
      (∫ p, K p ∂w.neg.prod w.pos) + ∫ p, K p ∂w.neg.prod w.neg := by
  have h1 : Integrable K (w.prod w).total := by
    have : (w.prod w).total = w.total.prod w.total := by
      simp only [total, prod, Measure.prod_add, Measure.add_prod]
      abel
    rwa [this]
  have h2 := integrable_add_measure.mp h1
  have h3 := integrable_add_measure.mp h2.1
  have h4 := integrable_add_measure.mp h2.2
  unfold energy eval prod
  rw [integral_add_measure h3.1 h3.2, integral_add_measure h4.1 h4.2]
  ring

/-- Equal parts cancel in the energy for every kernel. -/
theorem energy_self (K : X × X → ℝ) {w : Weight X} (h : w.pos = w.neg) :
    w.energy K = 0 := by
  change (∫ p, K p ∂(w.pos.prod w.pos + w.neg.prod w.neg)) -
    ∫ p, K p ∂(w.pos.prod w.neg + w.neg.prod w.pos) = 0
  rw [h, sub_self]

theorem total_sub (v w : Weight X) : (v.sub w).total = v.total + w.total := by
  simp only [total, sub]
  abel

theorem total_prod (v : Weight X) (w : Weight Y) :
    (v.prod w).total = v.total.prod w.total := by
  simp only [total, prod, Measure.prod_add, Measure.add_prod]
  abel

theorem integrable_parts {w : Weight X} {f : X → ℝ} (hf : Integrable f w.total) :
    Integrable f w.pos ∧ Integrable f w.neg := integrable_add_measure.mp hf

theorem eval_add {w : Weight X} {f g : X → ℝ} (hf : Integrable f w.total)
    (hg : Integrable g w.total) : w.eval (fun x => f x + g x) = w.eval f + w.eval g := by
  have h1 := integrable_parts hf
  have h2 := integrable_parts hg
  unfold eval
  rw [integral_add h1.1 h2.1, integral_add h1.2 h2.2]
  ring

theorem eval_mul (w : Weight X) (c : ℝ) (f : X → ℝ) :
    w.eval (fun x => c * f x) = c * w.eval f := by
  unfold eval
  rw [integral_const_mul, integral_const_mul]
  ring

theorem eval_subfun {w : Weight X} {f g : X → ℝ} (hf : Integrable f w.total)
    (hg : Integrable g w.total) : w.eval (fun x => f x - g x) = w.eval f - w.eval g := by
  have h1 := integrable_parts hf
  have h2 := integrable_parts hg
  unfold eval
  rw [integral_sub h1.1 h2.1, integral_sub h1.2 h2.2]
  ring

theorem eval_sub {v w : Weight X} {f : X → ℝ} (hv : Integrable f v.total)
    (hw : Integrable f w.total) : (v.sub w).eval f = v.eval f - w.eval f := by
  have h1 := integrable_parts hv
  have h2 := integrable_parts hw
  unfold eval sub
  rw [integral_add_measure h1.1 h2.2, integral_add_measure h1.2 h2.1]
  ring

/-- Integrals depend only on the signed measure, not on the chosen parts. -/
theorem eval_congr {v w : Weight X} {f : X → ℝ} (h : v.pos + w.neg = w.pos + v.neg)
    (hv : Integrable f v.total) (hw : Integrable f w.total) : v.eval f = w.eval f := by
  have h1 := integrable_parts hv
  have h2 := integrable_parts hw
  have he : (∫ x, f x ∂(v.pos + w.neg)) = ∫ x, f x ∂(w.pos + v.neg) := by rw [h]
  rw [integral_add_measure h1.1 h2.2, integral_add_measure h2.1 h1.2] at he
  unfold eval
  linarith

theorem eval_congr_ae {w : Weight X} {f g : X → ℝ} (h : f =ᵐ[w.total] g) :
    w.eval f = w.eval g := by
  have hp := ae_add_measure_iff.mp h
  unfold eval
  rw [integral_congr_ae hp.1, integral_congr_ae hp.2]

/-- A signed integral is close when the two functions are close in absolute
integral. Integrability of the first function is part of the conclusion. -/
theorem close {w : Weight X} {K F : X → ℝ} {e : ℝ}
    (hK : AEStronglyMeasurable K w.total) (hF : Integrable F w.total) (he : 0 ≤ e)
    (h : ∫⁻ x, ‖K x - F x‖ₑ ∂w.total ≤ ENNReal.ofReal e) :
    Integrable K w.total ∧ |w.eval K - w.eval F| ≤ e := by
  have hD : Integrable (fun x => K x - F x) w.total :=
    ⟨hK.sub hF.aestronglyMeasurable, lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩
  have hK' : Integrable K w.total := by
    have := hD.add hF
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hK', ?_⟩
  rw [← eval_subfun hK' hF]
  have hp := integrable_parts hD
  have h1 : |w.eval (fun x => K x - F x)| ≤ ∫ x, ‖K x - F x‖ ∂w.total := by
    unfold eval total
    rw [integral_add_measure hp.1.norm hp.2.norm]
    refine (abs_sub _ _).trans ?_
    simp only [← Real.norm_eq_abs]
    exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
  refine h1.trans ?_
  rw [integral_norm_eq_lintegral_eNorm hD.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal he h

end Weight

/-- Three-term approximation, with an auxiliary convergent family for every error. -/
theorem tendsto_of_approx {ι : Type*} {l : Filter ι} {u : ι → ℝ} {x : ℝ}
    (h : ∀ e : ℝ, 0 < e → ∃ (v : ι → ℝ) (y : ℝ), Tendsto v l (𝓝 y) ∧
      (∀ᶠ i in l, |u i - v i| ≤ e) ∧ |x - y| ≤ e) : Tendsto u l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨v, y, hv, hu, hx⟩ := h (e/4) (by positivity)
  filter_upwards [hu, Metric.tendsto_nhds.mp hv (e/4) (by positivity)] with i h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := abs_le.mp h1
  have h4 := abs_lt.mp h2
  have h5 := abs_le.mp hx
  rw [abs_lt]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- Continuous functions on a compact carrier are integrable. -/
theorem integrable_on_carrier {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {S : Set Z} (hS : IsCompact S)
    (hc : ∀ᵐ z ∂μ, z ∈ S) {f : Z → ℝ} (hf : ContinuousOn f S) : Integrable f μ := by
  have h : IntegrableOn f S μ := hf.integrableOn_compact hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hc] at h

/-! ## Weak convergence of signed products -/

section Products
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MetricSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] in
theorem carrier_prod {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {S : Set X} {T : Set Y}
    (hS : ∀ᵐ x ∂μ, x ∈ S) (hT : ∀ᵐ y ∂ν, y ∈ T) : ∀ᵐ z ∂μ.prod ν, z ∈ S ×ˢ T := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,
    Measure.quasiMeasurePreserving_snd.ae hT] with z h1 h2 using ⟨h1, h2⟩

theorem eval_tensor {v : Weight X} {w : Weight Y} {S : Set X} {T : Set Y}
    (hS : IsCompact S) (hT : IsCompact T) (hv : ∀ᵐ x ∂v.total, x ∈ S)
    (hw : ∀ᵐ y ∂w.total, y ∈ T) (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    (v.prod w).eval (fun z => f z.1 * g z.2) = v.eval f * w.eval g := by
  have hc : ∀ᵐ z ∂(v.prod w).total, z ∈ S ×ˢ T := by
    rw [Weight.total_prod]
    exact carrier_prod hv hw
  have hi : Integrable (fun z : X × Y => f z.1 * g z.2) (v.prod w).total :=
    integrable_on_carrier (hS.prod hT) hc (by fun_prop)
  have hp := Weight.integrable_parts hi
  have h1 := integrable_add_measure.mp hp.1
  have h2 := integrable_add_measure.mp hp.2
  unfold Weight.eval Weight.prod
  rw [integral_add_measure h1.1 h1.2, integral_add_measure h2.1 h2.2,
    integral_prod_mul (fun x => f x) (fun y => g y), integral_prod_mul (fun x => f x) (fun y => g y),
    integral_prod_mul (fun x => f x) (fun y => g y), integral_prod_mul (fun x => f x) (fun y => g y)]
  ring

/-- Products of signed weights converge weakly if the factors do, their
carriers stay in fixed compact sets and their masses stay bounded. -/
theorem prod_tendsto {ι : Type*} {l : Filter ι} {v : ι → Weight X} {w : ι → Weight Y}
    {v' : Weight X} {w' : Weight Y} {S : Set X} {T : Set Y} (hS : IsCompact S)
    (hT : IsCompact T) (cv : ∀ᶠ i in l, ∀ᵐ x ∂(v i).total, x ∈ S)
    (cw : ∀ᶠ i in l, ∀ᵐ y ∂(w i).total, y ∈ T)
    (cv' : ∀ᵐ x ∂v'.total, x ∈ S) (cw' : ∀ᵐ y ∂w'.total, y ∈ T) {M N : ℝ≥0}
    (mv : ∀ᶠ i in l, (v i).total univ ≤ M) (mw : ∀ᶠ i in l, (w i).total univ ≤ N)
    (tv : ∀ f : C(X, ℝ), Tendsto (fun i => (v i).eval f) l (𝓝 (v'.eval f)))
    (tw : ∀ g : C(Y, ℝ), Tendsto (fun i => (w i).eval g) l (𝓝 (w'.eval g)))
    (F : C(X × Y, ℝ)) :
    Tendsto (fun i => ((v i).prod (w i)).eval F) l (𝓝 ((v'.prod w').eval F)) := by
  have hST := hS.prod hT
  have carry {a : Weight X} {b : Weight Y} (ha : ∀ᵐ x ∂a.total, x ∈ S)
      (hb : ∀ᵐ y ∂b.total, y ∈ T) : ∀ᵐ z ∂(a.prod b).total, z ∈ S ×ˢ T := by
    rw [Weight.total_prod]
    exact carrier_prod ha hb
  let s : Set C(X × Y, ℝ) := {h | ∃ (f : C(X, ℝ)) (g : C(Y, ℝ)), ∀ z, h z = f z.1 * g z.2}
  let A : Subalgebra ℝ C(X × Y, ℝ) := Algebra.adjoin ℝ s
  have closed : ∀ h ∈ Submonoid.closure s, h ∈ s := by
    intro h hh
    induction hh using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, 1, fun z => by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, g, hf⟩ := hx
      obtain ⟨f', g', hf'⟩ := hy
      refine ⟨f * f', g * g', fun z => ?_⟩
      simp only [mul_apply, hf, hf']
      ring
  have conv : ∀ G ∈ A, Tendsto (fun i => ((v i).prod (w i)).eval G) l
      (𝓝 ((v'.prod w').eval G)) := by
    intro G hG
    have hG' : G ∈ Submodule.span ℝ (Submonoid.closure s : Set C(X × Y, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, g, hf⟩ := closed x hx
      have he : (x : X × Y → ℝ) = fun z => f z.1 * g z.2 := funext hf
      rw [he, eval_tensor hS hT cv' cw']
      refine ((tv f).mul (tw g)).congr' ?_
      filter_upwards [cv, cw] with i h1 h2
      exact (eval_tensor hS hT h1 h2 f g).symm
    | zero => simpa [Weight.eval] using tendsto_const_nhds
    | add x y hx hy h1 h2 =>
      have hz (a : Weight X) (b : Weight Y) (ha : ∀ᵐ x ∂a.total, x ∈ S)
          (hb : ∀ᵐ y ∂b.total, y ∈ T) :
          (a.prod b).eval (x + y : C(X × Y, ℝ)) = (a.prod b).eval x + (a.prod b).eval y :=
        Weight.eval_add (integrable_on_carrier hST (carry ha hb) x.continuous.continuousOn)
          (integrable_on_carrier hST (carry ha hb) y.continuous.continuousOn)
      rw [hz v' w' cv' cw']
      have toA {z : C(X × Y, ℝ)} (hz : z ∈ Submodule.span ℝ (Submonoid.closure s : Set _)) :
          z ∈ A := by
        rw [← Algebra.adjoin_eq_span] at hz
        exact hz
      refine ((h1 (toA hx)).add (h2 (toA hy))).congr' ?_
      filter_upwards [cv, cw] with i h3 h4
      exact (hz _ _ h3 h4).symm
    | smul c x hx h1 =>
      have toA {z : C(X × Y, ℝ)} (hz : z ∈ Submodule.span ℝ (Submonoid.closure s : Set _)) :
          z ∈ A := by
        rw [← Algebra.adjoin_eq_span] at hz
        exact hz
      have hz (b : Weight (X × Y)) : b.eval (c • x : C(X × Y, ℝ)) = c * b.eval x :=
        Weight.eval_mul b c x
      simp only [hz]
      exact (h1 (toA hx)).const_mul c
  have sep : A.SeparatesPoints := by
    intro p q hpq
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
      let G : C(X × Y, ℝ) := ⟨fun z => dist z.2 q.2, by fun_prop⟩
      refine ⟨G, ⟨G, Algebra.subset_adjoin ⟨1, ⟨fun y => dist y q.2, by fun_prop⟩,
        fun z => by simp [G]⟩, rfl⟩, ?_⟩
      simpa [G] using h2
    · let G : C(X × Y, ℝ) := ⟨fun z => dist z.1 q.1, by fun_prop⟩
      refine ⟨G, ⟨G, Algebra.subset_adjoin ⟨⟨fun x => dist x q.1, by fun_prop⟩, 1,
        fun z => by simp [G]⟩, rfl⟩, ?_⟩
      simpa [G] using h
  refine tendsto_of_approx fun e he => ?_
  let B : ℝ≥0 := M * N + ((v'.prod w').total univ).toNNReal + 1
  have hB : 0 < (B : ℝ) := by positivity
  obtain ⟨G, hG, hGF⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep F hST (div_pos he hB)
  have near {a : Weight X} {b : Weight Y} (ha : ∀ᵐ x ∂a.total, x ∈ S)
      (hb : ∀ᵐ y ∂b.total, y ∈ T) (hm : (a.prod b).total univ ≤ B) :
      |(a.prod b).eval F - (a.prod b).eval G| ≤ e := by
    refine (Weight.close (F.continuous.aestronglyMeasurable)
      (integrable_on_carrier hST (carry ha hb) G.continuous.continuousOn) he.le ?_).2
    calc
      ∫⁻ z, ‖F z - G z‖ₑ ∂(a.prod b).total ≤ ∫⁻ _, ENNReal.ofReal (e / B) ∂(a.prod b).total := by
        refine lintegral_mono_ae ?_
        filter_upwards [carry ha hb] with z hz
        rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
        exact ENNReal.ofReal_le_ofReal (hGF z hz).le
      _ = ENNReal.ofReal (e / B) * (a.prod b).total univ := lintegral_const _
      _ ≤ ENNReal.ofReal (e / B) * B := by gcongr
      _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (div_pos he hB).le,
          div_mul_cancel₀ _ hB.ne']
  refine ⟨_, _, conv G hG, ?_, near cv' cw' ?_⟩
  · filter_upwards [cv, cw, mv, mw] with i h1 h2 h3 h4
    refine near h1 h2 ?_
    rw [Weight.total_prod, ← univ_prod_univ, Measure.prod_prod]
    refine (mul_le_mul' h3 h4).trans ?_
    norm_cast
    exact le_add_right (le_add_right le_rfl)
  · rw [← ENNReal.coe_toNNReal (measure_ne_top (v'.prod w').total univ)]
    norm_cast
    exact le_add_right (le_add_left le_rfl)

end Products

/-! ## Truncation at the diagonal -/

section Diagonal
variable {X : Type*} [MetricSpace X]

/-- Pairs at distance less than r. -/
def near (r : ℝ) : Set (X × X) := {p | dist p.1 p.2 < r}

theorem isOpen_near (r : ℝ) : IsOpen (near r : Set (X × X)) :=
  isOpen_lt (by fun_prop) continuous_const

theorem near_mono {r s : ℝ} (h : r ≤ s) : (near r : Set (X × X)) ⊆ near s :=
  fun _ hp => lt_of_lt_of_le hp h

/-- A continuous function of the distance, zero up to r/2 and one from r on. -/
def cutoff (r : ℝ) (p : X × X) : ℝ := min 1 (max 0 (2 * dist p.1 p.2 / r - 1))

theorem cutoff_continuous (r : ℝ) : Continuous (cutoff r : X × X → ℝ) := by
  unfold cutoff
  fun_prop

theorem cutoff_nonneg (r : ℝ) (p : X × X) : 0 ≤ cutoff r p :=
  le_min zero_le_one (le_max_left _ _)

theorem cutoff_le_one (r : ℝ) (p : X × X) : cutoff r p ≤ 1 := min_le_left _ _

theorem cutoff_zero {r : ℝ} (hr : 0 < r) {p : X × X} (h : dist p.1 p.2 ≤ r / 2) :
    cutoff r p = 0 := by
  have h1 : 2 * dist p.1 p.2 / r - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hr]
    linarith
  rw [cutoff, max_eq_left h1, min_eq_right zero_le_one]

theorem cutoff_one {r : ℝ} (hr : 0 < r) {p : X × X} (h : r ≤ dist p.1 p.2) :
    cutoff r p = 1 := by
  have h1 : 1 ≤ 2 * dist p.1 p.2 / r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  rw [cutoff, min_eq_left (h1.trans (le_max_right _ _))]

/-- Cutting off the diagonal makes an off-diagonal continuous kernel continuous.
The kernel is only constrained on the carrier S. -/
theorem cutoff_continuousOn {S : Set (X × X)} {K : X × X → ℝ}
    (hK : ContinuousOn K (S ∩ {p | p.1 ≠ p.2})) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p => cutoff r p * K p) S := by
  intro p hp
  by_cases h : p.1 = p.2
  · have hz : (fun p => cutoff r p * K p) =ᶠ[𝓝[S] p] fun _ => (0 : ℝ) := by
      have hn : near (r / 2) ∈ 𝓝 p := (isOpen_near (r / 2)).mem_nhds (by
        change dist p.1 p.2 < r / 2
        rw [h, dist_self]
        positivity)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with q hq
      rw [cutoff_zero hr (le_of_lt hq), zero_mul]
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hz
      (by rw [cutoff_zero hr (by rw [h, dist_self]; positivity), zero_mul])
  · have ho : IsOpen {p : X × X | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have h1 : ContinuousWithinAt K S p :=
      (hK p ⟨hp, h⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h)))
    exact (cutoff_continuous r).continuousWithinAt.mul h1

variable [MeasurableSpace X]

/-- The absolute kernel energy near the diagonal is small uniformly along l. -/
def NearSmall {ι : Type*} (l : Filter ι) (ρ : ι → Measure (X × X))
    (K : ι → X × X → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧
    ∀ᶠ i in l, ∫⁻ p in near r, ‖K i p‖ₑ ∂ρ i ≤ ENNReal.ofReal e

/-- The same condition for one measure and one kernel. -/
def NearSmallAt (ρ : Measure (X × X)) (K : X × X → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∫⁻ p in near r, ‖K p‖ₑ ∂ρ ≤ ENNReal.ofReal e

/-- Uniform convergence of kernels on separated pairs. Only pairs seen by the
approximating measures count, so a lattice kernel is tested at lattice points. -/
def OffDiagonal {ι : Type*} (l : Filter ι) (ρ : ι → Measure (X × X))
    (K : ι → X × X → ℝ) (K' : X × X → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 < e →
    ∀ᶠ i in l, ∀ᵐ p ∂ρ i, r ≤ dist p.1 p.2 → |K i p - K' p| ≤ e

omit [MetricSpace X] in
theorem OffDiagonal.of_uniform [MetricSpace X] {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure (X × X)} {K : ι → X × X → ℝ} {K' : X × X → ℝ}
    (h : ∀ r : ℝ, 0 < r → TendstoUniformlyOn K K' l {p | r ≤ dist p.1 p.2}) :
    OffDiagonal l ρ K K' := by
  intro r hr e he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h r hr) e he] with i hi
  refine Eventually.of_forall fun p hp => ?_
  have := hi p hp
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

theorem OffDiagonal.refl {ι : Type*} (l : Filter ι) (ρ : ι → Measure (X × X))
    (K : X × X → ℝ) : OffDiagonal l ρ (fun _ => K) K := by
  intro r _ e he
  refine Eventually.of_forall fun i => Eventually.of_forall fun p _ => ?_
  rw [sub_self, abs_zero]
  exact he.le

variable [BorelSpace X] [SecondCountableTopology X]

/-- An off-diagonal continuous kernel is measurable for a measure not charging
the diagonal and supported in the carrier. -/
theorem offdiag_measurable {ρ : Measure (X × X)} {S : Set (X × X)} (hS : IsCompact S)
    (hc : ∀ᵐ p ∂ρ, p ∈ S) (hd : ∀ᵐ p ∂ρ, p.1 ≠ p.2) {K : X × X → ℝ}
    (hK : ContinuousOn K (S ∩ {p | p.1 ≠ p.2})) : AEStronglyMeasurable K ρ := by
  have ho : IsOpen {p : X × X | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have h := hK.aestronglyMeasurable (μ := ρ) (hS.measurableSet.inter ho.measurableSet)
  rwa [Measure.restrict_eq_self_of_ae_mem (hc.and hd)] at h

/-- The absolute error made by the cutoff. -/
theorem truncation_error {ρ : Measure (X × X)} {k K : X × X → ℝ} {r c : ℝ} (hr : 0 < r)
    (hc : 0 ≤ c) (h : ∀ᵐ p ∂ρ, r / 2 ≤ dist p.1 p.2 → |k p - K p| ≤ c) :
    ∫⁻ p, ‖k p - cutoff r p * K p‖ₑ ∂ρ ≤
      (∫⁻ p in near r, ‖k p‖ₑ ∂ρ) + ENNReal.ofReal c * ρ univ := by
  rw [← lintegral_indicator (isOpen_near r).measurableSet, ← lintegral_const,
    ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with p hp
  have h0 := cutoff_nonneg r p
  have h1 := cutoff_le_one r p
  by_cases hd : dist p.1 p.2 < r
  · rw [indicator_of_mem (show p ∈ near r from hd), Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) hc]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hd' : r / 2 ≤ dist p.1 p.2
    · have h2 : k p - cutoff r p * K p = (1 - cutoff r p) * k p + cutoff r p * (k p - K p) := by
        ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
      refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hp hd')
    · rw [cutoff_zero hr (le_of_not_ge hd'), zero_mul, sub_zero]
      exact le_add_of_nonneg_right hc
  · have hd' := not_lt.mp hd
    rw [indicator_of_notMem (show p ∉ near r from hd), zero_add, cutoff_one hr hd', one_mul,
      Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hp ((half_le_self hr.le).trans hd'))

/-- A function continuous on the compact carrier can be tested against weak
convergence, by Tietze extension. -/
theorem tendsto_on_carrier {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z]
    {l : Filter ι} {W : ι → Weight Z} {W' : Weight Z} {S : Set Z} (hS : IsCompact S)
    (c : ∀ᶠ i in l, ∀ᵐ z ∂(W i).total, z ∈ S) (c' : ∀ᵐ z ∂W'.total, z ∈ S)
    (weak : ∀ G : C(Z, ℝ), Tendsto (fun i => (W i).eval G) l (𝓝 (W'.eval G)))
    {F : Z → ℝ} (hF : ContinuousOn F S) :
    Tendsto (fun i => (W i).eval F) l (𝓝 (W'.eval F)) := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hS.isClosed
    (⟨S.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF⟩ : C(S, ℝ))
  have hG' : ∀ z ∈ S, G z = F z := fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩
  have he {w : Weight Z} (h : ∀ᵐ z ∂w.total, z ∈ S) : w.eval G = w.eval F :=
    Weight.eval_congr_ae (h.mono hG')
  rw [← he c']
  refine (weak G).congr' ?_
  filter_upwards [c] with i hi using he hi

/-- Varying kernels against varying signed measures on the square. Truncate
both kernels at the diagonal. The absolute energies near the diagonal are
uniformly small, and the truncated limit kernel is a continuous test. -/
theorem kernel_tendsto {ι : Type*} {l : Filter ι} {W : ι → Weight (X × X)}
    {W' : Weight (X × X)} {K : ι → X × X → ℝ} {K' : X × X → ℝ} {S : Set (X × X)}
    (hS : IsCompact S) (c : ∀ᶠ i in l, ∀ᵐ p ∂(W i).total, p ∈ S)
    (c' : ∀ᵐ p ∂W'.total, p ∈ S) {M : ℝ≥0} (mass : ∀ᶠ i in l, (W i).total univ ≤ M)
    (weak : ∀ G : C(X × X, ℝ), Tendsto (fun i => (W i).eval G) l (𝓝 (W'.eval G)))
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) (W i).total)
    (meas' : AEStronglyMeasurable K' W'.total)
    (cont : ContinuousOn K' (S ∩ {p | p.1 ≠ p.2}))
    (small : NearSmall l (fun i => (W i).total) K) (small' : NearSmallAt W'.total K')
    (off : OffDiagonal l (fun i => (W i).total) K K') :
    Integrable K' W'.total ∧ (∀ᶠ i in l, Integrable (K i) (W i).total) ∧
      Tendsto (fun i => (W i).eval (K i)) l (𝓝 (W'.eval K')) := by
  have key : ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧
      (∀ᶠ i in l, Integrable (K i) (W i).total ∧
        |(W i).eval (K i) - (W i).eval (fun p => cutoff r p * K' p)| ≤ e) ∧
      (Integrable K' W'.total ∧
        |W'.eval K' - W'.eval (fun p => cutoff r p * K' p)| ≤ e) := by
    intro e he
    obtain ⟨r1, hr1, h1⟩ := small (e / 2) (by positivity)
    obtain ⟨r2, hr2, h2⟩ := small' e he
    have hr : 0 < min r1 r2 := lt_min hr1 hr2
    have hF := cutoff_continuousOn cont hr
    have hM : (0 : ℝ) < 2 * (M + 1) := by positivity
    refine ⟨min r1 r2, hr, ?_, ?_⟩
    · filter_upwards [h1, c, mass, meas, off (min r1 r2 / 2) (by positivity)
        (e / (2 * (M + 1))) (by positivity)] with i h3 h4 h5 h6 h7
      refine Weight.close h6 (integrable_on_carrier hS h4 hF) he.le ?_
      refine (truncation_error hr (by positivity) h7).trans ?_
      calc
        _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / (2 * (M + 1))) * M :=
          add_le_add ((lintegral_mono_set (near_mono (min_le_left _ _))).trans h3)
            (by gcongr)
        _ = ENNReal.ofReal (e / 2 + e / (2 * (M + 1)) * M) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h8 : e / (2 * (M + 1)) * M ≤ e / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hM two_pos]
            nlinarith [M.coe_nonneg]
          linarith
    · refine Weight.close meas' (integrable_on_carrier hS c' hF) he.le ?_
      refine (truncation_error (c := 0) hr le_rfl (Eventually.of_forall fun p _ => ?_)).trans ?_
      · rw [sub_self, abs_zero]
      · rw [ENNReal.ofReal_zero, zero_mul, add_zero]
        exact (lintegral_mono_set (near_mono (min_le_right _ _))).trans h2
  obtain ⟨_, _, h1, h2⟩ := key 1 one_pos
  refine ⟨h2.1, h1.mono fun i hi => hi.1, tendsto_of_approx fun e he => ?_⟩
  obtain ⟨r, hr, h3, h4⟩ := key e he
  exact ⟨_, _, tendsto_on_carrier hS c c' weak (cutoff_continuousOn cont hr),
    h3.mono fun i hi => hi.2, h4.2⟩

/-- For positive measures the limit inherits the smallness near the diagonal,
provided it does not charge the diagonal. This is Fatou's lemma for weak
convergence, applied to kernels cut off on both sides. -/
theorem near_limit {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → Measure (X × X)}
    [∀ i, IsFiniteMeasure (ρ i)] {ρ' : Measure (X × X)} [IsFiniteMeasure ρ']
    {K : ι → X × X → ℝ} {K' : X × X → ℝ} {S : Set (X × X)}
    (hS : IsCompact S) (c : ∀ᶠ i in l, ∀ᵐ p ∂ρ i, p ∈ S) (c' : ∀ᵐ p ∂ρ', p ∈ S)
    {M : ℝ≥0} (mass : ∀ᶠ i in l, ρ i univ ≤ M)
    (weak : ∀ F : X × X → ℝ, ContinuousOn F S →
      Tendsto (fun i => ∫ p, F p ∂ρ i) l (𝓝 (∫ p, F p ∂ρ')))
    (diag : ∀ᵐ p ∂ρ', p.1 ≠ p.2) (cont : ContinuousOn K' (S ∩ {p | p.1 ≠ p.2}))
    (small : NearSmall l ρ K) (off : OffDiagonal l ρ K K') : NearSmallAt ρ' K' := by
  intro e he
  obtain ⟨r, hr, h1⟩ := small (e / 2) (by positivity)
  have hM : (0 : ℝ) < 2 * (M + 1) := by positivity
  refine ⟨r / 2, by positivity, ?_⟩
  have band (s : ℝ) (hs : 0 < s) :
      ∫⁻ p in {p : X × X | s ≤ dist p.1 p.2 ∧ dist p.1 p.2 < r / 2}, ‖K' p‖ₑ ∂ρ' ≤
        ENNReal.ofReal e := by
    let F : X × X → ℝ := fun p => (1 - cutoff r p) * |cutoff s p * K' p|
    have hF : ContinuousOn F S :=
      (continuous_const.sub (cutoff_continuous r)).continuousOn.mul
        (cutoff_continuousOn cont hs).abs
    have hF0 (p) : 0 ≤ F p := mul_nonneg (sub_nonneg.mpr (cutoff_le_one r p)) (abs_nonneg _)
    have hlim : ∫ p, F p ∂ρ' ≤ e := by
      refine le_of_tendsto (weak F hF) ?_
      filter_upwards [h1, c, mass, off (s / 2) (by positivity) (e / (2 * (M + 1)))
        (by positivity)] with i h3 h4 h5 h6
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0)
        (integrable_on_carrier hS h4 hF).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal he.le ?_
      calc
        ∫⁻ p, ENNReal.ofReal (F p) ∂ρ i ≤ ∫⁻ p, ((near r).indicator (fun p => ‖K i p‖ₑ) p +
            ENNReal.ofReal (e / (2 * (M + 1)))) ∂ρ i := by
          refine lintegral_mono_ae ?_
          filter_upwards [h6] with p hp
          by_cases hd : dist p.1 p.2 < r
          · rw [indicator_of_mem (show p ∈ near r from hd), Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hd' : s / 2 ≤ dist p.1 p.2
            · have h7 : F p ≤ |K' p| := by
                refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
                · linarith [cutoff_nonneg r p]
                · rw [abs_mul, abs_of_nonneg (cutoff_nonneg s p)]
                  exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one s p)
              have h8 := hp hd'
              have h9 := abs_sub_abs_le_abs_sub (K' p) (K i p)
              rw [abs_sub_comm] at h9
              linarith
            · have : F p = 0 := by
                simp only [F, cutoff_zero hs (le_of_not_ge hd'), zero_mul, abs_zero, mul_zero]
              rw [this]
              positivity
          · have : F p = 0 := by
              simp only [F, cutoff_one hr (not_lt.mp hd), sub_self, zero_mul]
            rw [this, ENNReal.ofReal_zero]
            exact zero_le
        _ = (∫⁻ p in near r, ‖K i p‖ₑ ∂ρ i) + ENNReal.ofReal (e / (2 * (M + 1))) * ρ i univ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_indicator (isOpen_near r).measurableSet, lintegral_const]
        _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / (2 * (M + 1))) * M := by gcongr
        _ = ENNReal.ofReal (e / 2 + e / (2 * (M + 1)) * M) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h8 : e / (2 * (M + 1)) * M ≤ e / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hM two_pos]
            nlinarith [M.coe_nonneg]
          linarith
    have hset : MeasurableSet {p : X × X | s ≤ dist p.1 p.2 ∧ dist p.1 p.2 < r / 2} :=
      (isClosed_le continuous_const continuous_dist).measurableSet.inter
        (isOpen_lt continuous_dist continuous_const).measurableSet
    calc
      _ ≤ ∫⁻ p in {p : X × X | s ≤ dist p.1 p.2 ∧ dist p.1 p.2 < r / 2},
          ENNReal.ofReal (F p) ∂ρ' := by
        refine setLIntegral_mono' hset fun p hp => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        simp only [F, cutoff_one hs hp.1, cutoff_zero hr hp.2.le, one_mul, sub_zero, le_refl]
      _ ≤ ∫⁻ p, ENNReal.ofReal (F p) ∂ρ' := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ p, F p ∂ρ') :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_on_carrier hS c' hF)
          (Eventually.of_forall hF0)).symm
      _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal hlim
  let B : ℕ → Set (X × X) := fun n => {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 ∧
    dist p.1 p.2 < r / 2}
  have hB : Monotone B := fun m n hmn p hp =>
    ⟨(one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hp.1, hp.2⟩
  have hsub : near (r / 2) ∩ {p : X × X | p.1 ≠ p.2} ⊆ ⋃ n, B n := by
    rintro p ⟨hp, hne⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact mem_iUnion.mpr ⟨n, hn.le, hp⟩
  have heq : ∫⁻ p in near (r / 2), ‖K' p‖ₑ ∂ρ' =
      ∫⁻ p in near (r / 2) ∩ {p : X × X | p.1 ≠ p.2}, ‖K' p‖ₑ ∂ρ' := by
    refine setLIntegral_congr ?_
    filter_upwards [diag] with p hp
    exact ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩
  rw [heq]
  refine (lintegral_mono_set hsub).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hB.directed_le]
  exact iSup_le fun n => band _ (by positivity)

end Diagonal

/-! ## Quadratic ball growth and the dyadic sum -/

section Growth
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Quadratic growth of balls of radius at least a. For a = 0 all radii count. -/
def Growth (μ : Measure X) (A a : ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), a ≤ r → 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ 2)

theorem Growth.mono {μ : Measure X} {A B a b : ℝ} (h : Growth μ A a) (hA : A ≤ B)
    (ha : a ≤ b) : Growth μ B b := fun x r hr hp =>
  (h x r (ha.trans hr) hp).trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem Growth.of_le {μ ν : Measure X} {A a : ℝ} (h : Growth μ A a) (hm : ν ≤ μ) :
    Growth ν A a := fun x r hr hp => (hm _).trans (h x r hr hp)

theorem Growth.add {μ ν : Measure X} {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : Growth μ A a) (h' : Growth ν B a) : Growth (μ + ν) (A + B) a := by
  intro x r hr hp
  rw [add_apply, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (h x r hr hp) (h' x r hr hp)

/-- A measure with growth at every positive radius has no atoms. -/
theorem Growth.singleton {μ : Measure X} {A : ℝ} (h : Growth μ A 0) (x : X) : μ {x} = 0 := by
  have hl : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => A * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous (fun r : ℝ => A * r ^ 2) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h1
  refine le_antisymm (ge_of_tendsto hl ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans
    (h x r (le_of_lt hr) hr)

/-- Growth bounds the whole mass when the carrier is bounded. -/
theorem Growth.mass {S : Set X} (hS : Bornology.IsBounded S) (A : ℝ) :
    ∃ M : ℝ≥0, ∀ (μ : Measure X) (a : ℝ), a ≤ 1 → Growth μ A a → (∀ᵐ x ∂μ, x ∈ S) →
      μ univ ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · refine ⟨0, fun μ a _ _ h => ?_⟩
    have : μ univ = 0 := by simpa [ae_iff] using h
    rw [this]
    exact zero_le
  obtain ⟨R, hR⟩ := hS.subset_ball x
  refine ⟨(A * (max R 1) ^ 2).toNNReal, fun μ a ha h hc => ?_⟩
  have hu : μ univ = μ (Metric.ball x (max R 1)) := by
    refine measure_congr ?_
    filter_upwards [hc] with y hy
    exact ⟨fun _ => Metric.ball_subset_ball (le_max_left _ _) (hR hy), fun _ => mem_univ _⟩
  rw [hu]
  exact h x _ (ha.trans (le_max_right _ _)) (lt_of_lt_of_le one_pos (le_max_right _ _))

variable [BorelSpace X]

/-- Dyadic summation at one point. The shell with regularized distance
between t/2 and t has mass at most A t² and kernel at most 2C/t. Shells
below the mesh are empty, so growth is only needed from radius a on. -/
theorem dyadic_row {μ : Measure X} {A C a r : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hr : 0 < r) (har : a ≤ r) {x : X} {k : X → ℝ}
    (grow : ∀ t : ℝ, a ≤ t → 0 < t → t ≤ 2 * r →
      μ (Metric.ball x t) ≤ ENNReal.ofReal (A * t ^ 2))
    (hk : ∀ᵐ y ∂μ, |k y| * (dist x y + a) ≤ C) :
    ∫⁻ y in Metric.ball x r, ‖k y‖ₑ ∂μ ≤ ENNReal.ofReal (8 * C * A * r) := by
  let T : ℕ → ℝ := fun j => 2 * r * (1 / 2) ^ j
  have hT (j) : 0 < T j := by positivity
  have hT1 (j) : T j ≤ 2 * r :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  let s : ℕ → Set X := fun j => {y | T j / 2 ≤ dist x y + a ∧ dist x y + a < T j}
  have hs (j) : MeasurableSet (s j) :=
    have hd : Measurable fun y => dist x y + a :=
      ((continuous_const.dist continuous_id).add continuous_const).measurable
    (measurableSet_le measurable_const hd).inter (measurableSet_lt hd measurable_const)
  have shell (j) : ∫⁻ y in s j, ‖k y‖ₑ ∂μ ≤ ENNReal.ofReal (2 * C * A * T j) := by
    rcases (s j).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    have haT : a ≤ T j := by linarith [hz.2, dist_nonneg (x := x) (y := z)]
    calc
      ∫⁻ y in s j, ‖k y‖ₑ ∂μ ≤ ∫⁻ _ in s j, ENNReal.ofReal (2 * C / T j) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem (hs j)] with y h1 h2
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (hT j)]
        have := mul_le_mul_of_nonneg_left h2.1 (abs_nonneg (k y))
        linarith
      _ = ENNReal.ofReal (2 * C / T j) * μ (s j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * C / T j) * ENNReal.ofReal (A * T j ^ 2) := by
        gcongr
        refine (measure_mono fun y hy => ?_).trans (grow (T j) haT (hT j) (hT1 j))
        rw [Metric.mem_ball, dist_comm]
        linarith [hy.2]
      _ = ENNReal.ofReal (2 * C * A * T j) := by
        rw [← ENNReal.ofReal_mul (by have := hT j; positivity)]
        congr 1
        have := (hT j).ne'
        field_simp
  have cover : Metric.ball x r ⊆ (⋃ j, s j) ∪ {y | dist x y + a = 0} := by
    intro y hy
    rw [Metric.mem_ball, dist_comm] at hy
    rcases eq_or_lt_of_le (add_nonneg (dist_nonneg (x := x) (y := y)) ha) with h0 | h0
    · exact .inr h0.symm
    refine .inl (mem_iUnion.mpr ?_)
    have hlim : Tendsto T atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * r)
      rwa [mul_zero] at h1
    have hex : ∃ j, T j / 2 ≤ dist x y + a := by
      obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds h0)).exists
      exact ⟨j, by linarith [hT j]⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
    · rw [hz]
      change dist x y + a < 2 * r * (1 / 2) ^ 0
      rw [pow_zero, mul_one]
      linarith
    · have hn := Nat.find_min hex (Nat.sub_lt hz one_pos)
      rw [not_le] at hn
      refine hn.trans_eq ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hz
      rw [zero_add] at hm
      rw [hm, Nat.add_sub_cancel]
      simp only [T, pow_succ]
      ring
  have null : ∫⁻ y in {y | dist x y + a = 0}, ‖k y‖ₑ ∂μ = 0 := by
    refine setLIntegral_measure_zero _ _ ?_
    rcases ha.eq_or_lt with h0 | h0
    · have hl : Tendsto (fun t : ℝ => ENNReal.ofReal (A * t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => A * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have h2 : Continuous (fun t : ℝ => A * t ^ 2) := by fun_prop
          simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ENNReal.tendsto_ofReal h1
      refine le_antisymm (ge_of_tendsto hl ?_) zero_le
      filter_upwards [Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * r)] with t ht
      refine (measure_mono fun y hy => ?_).trans (grow t (by linarith [ht.1]) ht.1 ht.2)
      have hy' : dist x y + a = 0 := hy
      rw [Metric.mem_ball, dist_comm]
      linarith [ht.1]
    · rw [show {y | dist x y + a = 0} = (∅ : Set X) from ?_, measure_empty]
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have hy' : dist x y + a = 0 := hy
      linarith [dist_nonneg (x := x) (y := y)]
  have hsum : HasSum (fun j => 2 * C * A * T j) (8 * C * A * r) := by
    have := (hasSum_geometric_two.mul_left (2 * r)).mul_left (2 * C * A)
    convert this using 1
    ring
  calc
    _ ≤ ∫⁻ y in (⋃ j, s j) ∪ {y | dist x y + a = 0}, ‖k y‖ₑ ∂μ := lintegral_mono_set cover
    _ ≤ (∫⁻ y in ⋃ j, s j, ‖k y‖ₑ ∂μ) + ∫⁻ y in {y | dist x y + a = 0}, ‖k y‖ₑ ∂μ :=
      lintegral_union_le _ _ _
    _ = ∫⁻ y in ⋃ j, s j, ‖k y‖ₑ ∂μ := by rw [null, add_zero]
    _ ≤ ∑' j, ∫⁻ y in s j, ‖k y‖ₑ ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (2 * C * A * T j) := tsum_le_tsum shell
    _ = ENNReal.ofReal (8 * C * A * r) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hT j; positivity) hsum.summable,
        hsum.tsum_eq]

variable [SecondCountableTopology X]

/-- The absolute kernel energy within distance r of the diagonal is O(r). -/
theorem near_bound {μ ν : Measure X} [SFinite μ] [SFinite ν] {A C a r : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) (grow : Growth ν A a)
    {K : X × X → ℝ} (hK : ∀ᵐ p ∂μ.prod ν, |K p| * (dist p.1 p.2 + a) ≤ C) :
    ∫⁻ p in near r, ‖K p‖ₑ ∂μ.prod ν ≤ ENNReal.ofReal (8 * C * A * r) * μ univ := by
  rw [← lintegral_indicator (isOpen_near r).measurableSet, ← lintegral_const]
  refine (lintegral_prod_le _).trans (lintegral_mono_ae ?_)
  filter_upwards [Measure.ae_ae_of_ae_prod hK] with x hx
  refine le_trans (le_of_eq ?_) (dyadic_row hA hC ha hr har
    (fun t h1 h2 _ => grow x t h1 h2) hx)
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine lintegral_congr fun y => ?_
  by_cases h : dist x y < r
  · rw [indicator_of_mem (show (x, y) ∈ near r from h),
      indicator_of_mem (show y ∈ Metric.ball x r by rwa [Metric.mem_ball, dist_comm])]
  · rw [indicator_of_notMem (show (x, y) ∉ near r from h),
      indicator_of_notMem (show y ∉ Metric.ball x r by rwa [Metric.mem_ball, dist_comm])]

/-- Uniform growth and the regularized kernel bound make the energies near
the diagonal uniformly small as the mesh tends to zero. -/
theorem near_small {ι : Type*} {l : Filter ι} {μ ν : ι → Measure X} [∀ i, SFinite (μ i)]
    [∀ i, SFinite (ν i)] {K : ι → X × X → ℝ} {A C : ℝ} {a : ι → ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {M : ℝ≥0} (mass : ∀ᶠ i in l, μ i univ ≤ M) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (mesh : Tendsto a l (𝓝 0)) (grow : ∀ᶠ i in l, Growth (ν i) A (a i))
    (bound : ∀ᶠ i in l, ∀ᵐ p ∂(μ i).prod (ν i), |K i p| * (dist p.1 p.2 + a i) ≤ C) :
    NearSmall l (fun i => (μ i).prod (ν i)) K := by
  intro e he
  have hD : 0 < 8 * C * A * M + 1 := by positivity
  have hr : 0 < e / (8 * C * A * M + 1) := div_pos he hD
  refine ⟨_, hr, ?_⟩
  filter_upwards [mass, ha, mesh.eventually (gt_mem_nhds hr), grow, bound] with i h1 h2 h3 h4 h5
  refine (near_bound hA hC h2 hr h3.le h4 h5).trans ?_
  calc
    _ ≤ ENNReal.ofReal (8 * C * A * (e / (8 * C * A * M + 1))) * M := by gcongr
    _ = ENNReal.ofReal (8 * C * A * (e / (8 * C * A * M + 1)) * M) := by
      rw [ENNReal.ofReal_mul (q := (M : ℝ)) (by positivity), ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal e := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : 8 * C * A * (e / (8 * C * A * M + 1)) * M =
          e * ((8 * C * A * M) / (8 * C * A * M + 1)) := by ring
      rw [this]
      exact mul_le_of_le_one_right he.le ((div_le_one hD).mpr (by linarith))

theorem near_small_at {μ ν : Measure X} [IsFiniteMeasure μ] [SFinite ν] {K : X × X → ℝ}
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (grow : Growth ν A 0)
    (bound : ∀ᵐ p ∂μ.prod ν, |K p| * dist p.1 p.2 ≤ C) : NearSmallAt (μ.prod ν) K := by
  have h := near_small (ι := ℕ) (l := atTop) (μ := fun _ => μ) (ν := fun _ => ν)
    (K := fun _ => K) (a := fun _ => 0) hA hC (M := (μ univ).toNNReal)
    (Eventually.of_forall fun _ => (ENNReal.coe_toNNReal (measure_ne_top μ univ)).ge)
    (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds
    (Eventually.of_forall fun _ => grow)
    (Eventually.of_forall fun _ => by simpa only [add_zero] using bound)
  intro e he
  obtain ⟨r, hr, h1⟩ := h e he
  exact ⟨r, hr, h1.exists.choose_spec⟩

theorem offdiag_of_null {μ ν : Measure X} [SFinite μ] [SFinite ν] (null : ∀ x, ν {x} = 0) :
    ∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2 := by
  have ho : IsOpen {p : X × X | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  rw [Measure.ae_prod_iff_ae_ae ho.measurableSet]
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  have : {y : X | ¬ (x, y).1 ≠ (x, y).2} = {x} := by
    ext y
    simp [eq_comm]
  rw [this]
  exact null x

/-- Quadratic growth prevents the product from charging the diagonal. -/
theorem Growth.offdiag {μ ν : Measure X} [SFinite μ] [SFinite ν] {A : ℝ}
    (grow : Growth ν A 0) : ∀ᵐ p ∂μ.prod ν, p.1 ≠ p.2 := offdiag_of_null grow.singleton

omit [BorelSpace X] [SecondCountableTopology X] in
theorem Growth.locallyFinite {μ : Measure X} {A : ℝ} (h : Growth μ A 0) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    (h x 1 zero_le_one one_pos).trans_lt ENNReal.ofReal_lt_top⟩⟩

omit [SecondCountableTopology X] in
/-- Growth at the mesh scale becomes growth at all positive radii in a weak
limit. Thus surface measure inherits the bound from its lattice versions. -/
theorem Growth.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → Measure X}
    [∀ i, IsFiniteMeasure (μ i)] {μ' : Measure X} [IsFiniteMeasure μ'] {A : ℝ} {a : ι → ℝ}
    (hA : 0 ≤ A) (mesh : Tendsto a l (𝓝 0)) (grow : ∀ᶠ i in l, Growth (μ i) A (a i))
    (weak : ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂μ'))) : Growth μ' A 0 := by
  intro x r _ hr
  have outer (s : ℝ) (hs : r < s) : μ' (Metric.ball x r) ≤ ENNReal.ofReal (A * s ^ 2) := by
    have hsr : 0 < s - r := sub_pos.mpr hs
    let g : X → ℝ := fun y => min 1 (max 0 ((s - dist y x) / (s - r)))
    have hg : Continuous g := by fun_prop
    have g0 (y) : 0 ≤ g y := le_min zero_le_one (le_max_left _ _)
    have g1 (y) : g y ≤ 1 := min_le_left _ _
    let f : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg 1
      (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (g0 y)]; exact g1 y)
    have fg (y) : f y = g y := rfl
    have f0 (y) : 0 ≤ f y := g0 y
    have int (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν := f.integrable ν
    have hlim : ∫ y, f y ∂μ' ≤ A * s ^ 2 := by
      refine le_of_tendsto (weak f) ?_
      filter_upwards [grow, mesh.eventually (gt_mem_nhds (hr.trans hs))] with i h1 h2
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall f0)
        (int (μ i)).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine le_trans ?_ (h1 x s h2.le (hr.trans hs))
      rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Metric.ball x s
      · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (g1 y)
      · have h3 : f y = 0 := by
          rw [Metric.mem_ball, not_lt] at hy
          have : (s - dist y x) / (s - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsr.le
          rw [fg]
          simp only [g, max_eq_left this, min_eq_right zero_le_one]
        rw [h3, ENNReal.ofReal_zero]
        exact zero_le
    calc
      μ' (Metric.ball x r) = ∫⁻ y, (Metric.ball x r).indicator 1 y ∂μ' :=
        (lintegral_indicator_one Metric.isOpen_ball.measurableSet).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ' := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.ball x r
        · have h3 : f y = 1 := by
            rw [Metric.mem_ball] at hy
            have : 1 ≤ (s - dist y x) / (s - r) := by
              rw [le_div_iff₀ hsr]
              linarith
            rw [fg]
            simp only [g, min_eq_left (this.trans (le_max_right _ _))]
          rw [indicator_of_mem hy, h3, ENNReal.ofReal_one, Pi.one_apply]
        · rw [indicator_of_notMem hy]
          exact zero_le
      _ = ENNReal.ofReal (∫ y, f y ∂μ') :=
        (ofReal_integral_eq_lintegral_ofReal (int μ') (Eventually.of_forall f0)).symm
      _ ≤ ENNReal.ofReal (A * s ^ 2) := ENNReal.ofReal_le_ofReal hlim
  have hc : Tendsto (fun s : ℝ => ENNReal.ofReal (A * s ^ 2)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (A * r ^ 2))) := by
    have h2 : Continuous (fun s : ℝ => A * s ^ 2) := by fun_prop
    exact ENNReal.tendsto_ofReal ((h2.tendsto r).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using outer s hs

end Growth

/-! ## Convergence of signed energies -/

section Energy
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {ι : Type*} {l : Filter ι}

/-- The abstract limit for signed weights. Only the signed measures need to
converge. Smallness near the diagonal refers to the sums of the two parts. -/
theorem energy_of_small {w : ι → Weight X} {w' : Weight X} {K : ι → X × X → ℝ}
    {K' : X × X → ℝ} {S : Set X} (hS : IsCompact S)
    (c : ∀ᶠ i in l, ∀ᵐ x ∂(w i).total, x ∈ S) (c' : ∀ᵐ x ∂w'.total, x ∈ S)
    {M : ℝ≥0} (mass : ∀ᶠ i in l, (w i).total univ ≤ M)
    (weak : ∀ f : C(X, ℝ), Tendsto (fun i => (w i).eval f) l (𝓝 (w'.eval f)))
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) ((w i).total.prod (w i).total))
    (meas' : AEStronglyMeasurable K' (w'.total.prod w'.total))
    (cont : ContinuousOn K' ((S ×ˢ S) ∩ {p | p.1 ≠ p.2}))
    (small : NearSmall l (fun i => (w i).total.prod (w i).total) K)
    (small' : NearSmallAt (w'.total.prod w'.total) K')
    (off : OffDiagonal l (fun i => (w i).total.prod (w i).total) K K') :
    Integrable K' (w'.total.prod w'.total) ∧
      (∀ᶠ i in l, Integrable (K i) ((w i).total.prod (w i).total)) ∧
      Tendsto (fun i => (w i).energy (K i)) l (𝓝 (w'.energy K')) := by
  simp only [← Weight.total_prod] at *
  have hm : ∀ᶠ i in l, ((w i).prod (w i)).total univ ≤ (M * M : ℝ≥0) := by
    filter_upwards [mass] with i hi
    rw [Weight.total_prod, ← univ_prod_univ, Measure.prod_prod, ENNReal.coe_mul]
    exact mul_le_mul' hi hi
  refine kernel_tendsto (hS.prod hS) ?_ ?_ hm
    (prod_tendsto hS hS c c c' c' mass mass weak weak) meas meas' cont small small' off
  · filter_upwards [c] with i hi
    rw [Weight.total_prod]
    exact carrier_prod hi hi
  · rw [Weight.total_prod]
    exact carrier_prod c' c'

omit [SecondCountableTopology X] in
/-- Weak convergence of finite measures on a compact space, tested on functions
continuous there. -/
theorem finite_weak [CompactSpace X] {μ : ι → FiniteMeasure X} {μ' : FiniteMeasure X}
    (h : Tendsto μ l (𝓝 μ')) (f : C(X, ℝ)) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(μ' : Measure X))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (BoundedContinuousFunction.mkOfCompact f)

/-- The signed weight given by two finite measures. -/
def difference (p q : FiniteMeasure X) : Weight X :=
  ⟨p, q, inferInstance, inferInstance⟩

/-- Convergence of the energies of p i - q i on a compact metric space when
p i and q i converge weakly. The absolute kernel energies are uniformly small
near the diagonal for the approximations. The same statement for the limit
is proved here, given that the limit product does not charge the diagonal. -/
theorem energy_of_weak [CompactSpace X] [l.NeBot] {p q : ι → FiniteMeasure X}
    {p' q' : FiniteMeasure X} (hp : Tendsto p l (𝓝 p')) (hq : Tendsto q l (𝓝 q'))
    {K : ι → X × X → ℝ} {K' : X × X → ℝ}
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i)
      ((difference (p i) (q i)).total.prod (difference (p i) (q i)).total))
    (cont : ContinuousOn K' {z | z.1 ≠ z.2})
    (diag : ∀ᵐ z ∂(difference p' q').total.prod (difference p' q').total, z.1 ≠ z.2)
    (small : NearSmall l
      (fun i => (difference (p i) (q i)).total.prod (difference (p i) (q i)).total) K)
    (off : OffDiagonal l
      (fun i => (difference (p i) (q i)).total.prod (difference (p i) (q i)).total) K K') :
    Integrable K' ((difference p' q').total.prod (difference p' q').total) ∧
      Tendsto (fun i => (difference (p i) (q i)).energy (K i)) l
        (𝓝 ((difference p' q').energy K')) := by
  let w := fun i => difference (p i) (q i)
  let w' := difference p' q'
  have all {μ : Measure X} : ∀ᵐ x ∂μ, x ∈ (univ : Set X) := Eventually.of_forall mem_univ
  have cont' : ContinuousOn K' ((univ ×ˢ univ) ∩ {z : X × X | z.1 ≠ z.2}) :=
    cont.mono inter_subset_right
  have int (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) : Integrable f μ :=
    integrable_on_carrier isCompact_univ all f.continuous.continuousOn
  have weak (f : C(X, ℝ)) : Tendsto (fun i => (w i).eval f) l (𝓝 (w'.eval f)) :=
    (finite_weak hp f).sub (finite_weak hq f)
  have weakT (f : C(X, ℝ)) :
      Tendsto (fun i => ∫ x, f x ∂(w i).total) l (𝓝 (∫ x, f x ∂w'.total)) := by
    have h (a b : FiniteMeasure X) : ∫ x, f x ∂(difference a b).total =
        (∫ x, f x ∂(a : Measure X)) + ∫ x, f x ∂(b : Measure X) :=
      integral_add_measure (int _ f) (int _ f)
    simp only [w, w', h]
    exact (finite_weak hp f).add (finite_weak hq f)
  let M : ℝ≥0 := (w'.total.real univ + 1).toNNReal
  have mass : ∀ᶠ i in l, (w i).total univ ≤ M := by
    have h1 := weakT (1 : C(X, ℝ))
    simp only [one_apply, integral_const, smul_eq_mul, mul_one] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    rw [← ENNReal.ofReal_toReal (measure_ne_top (w i).total univ)]
    exact ENNReal.ofReal_le_ofReal hi.le
  have weakP (F : X × X → ℝ) (hF : ContinuousOn F (univ ×ˢ univ)) :
      Tendsto (fun i => ∫ z, F z ∂(w i).total.prod (w i).total) l
        (𝓝 (∫ z, F z ∂w'.total.prod w'.total)) := by
    have h := prod_tendsto (v := fun i => Weight.positive (w i).total)
      (w := fun i => Weight.positive (w i).total) (v' := Weight.positive w'.total)
      (w' := Weight.positive w'.total) (M := M) (N := M) isCompact_univ isCompact_univ
      (Eventually.of_forall fun _ => all) (Eventually.of_forall fun _ => all) all all
      (by simpa only [Weight.total_positive] using mass)
      (by simpa only [Weight.total_positive] using mass)
      (by simpa only [Weight.eval_positive] using weakT)
      (by simpa only [Weight.eval_positive] using weakT)
    have all' {ν : Measure (X × X)} : ∀ᵐ z ∂ν, z ∈ (univ : Set X) ×ˢ (univ : Set X) :=
      Eventually.of_forall fun z => ⟨mem_univ _, mem_univ _⟩
    have h1 := tendsto_on_carrier (isCompact_univ.prod isCompact_univ)
      (Eventually.of_forall fun i => all') all' h hF
    simp only [← Weight.energy_positive]
    exact h1
  have small' : NearSmallAt (w'.total.prod w'.total) K' := by
    refine near_limit (M := M * M) (isCompact_univ.prod isCompact_univ)
      (Eventually.of_forall fun i => carrier_prod all all) (carrier_prod all all) ?_ weakP diag
      cont' small off
    filter_upwards [mass] with i hi
    rw [← univ_prod_univ, Measure.prod_prod, ENNReal.coe_mul]
    exact mul_le_mul' hi hi
  have h := energy_of_small isCompact_univ (Eventually.of_forall fun _ => all) all mass weak
    meas (offdiag_measurable (isCompact_univ.prod isCompact_univ) (carrier_prod all all) diag
      cont') cont' small small' off
  exact ⟨h.1, h.2.2⟩

/-- The case of positive measures, in particular of probability measures. -/
theorem positive_energy_of_weak [CompactSpace X] [l.NeBot] {μ : ι → FiniteMeasure X}
    {μ' : FiniteMeasure X} (h : Tendsto μ l (𝓝 μ')) {K : ι → X × X → ℝ} {K' : X × X → ℝ}
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) ((μ i : Measure X).prod (μ i : Measure X)))
    (cont : ContinuousOn K' {z | z.1 ≠ z.2})
    (diag : ∀ᵐ z ∂(μ' : Measure X).prod (μ' : Measure X), z.1 ≠ z.2)
    (small : NearSmall l (fun i => (μ i : Measure X).prod (μ i : Measure X)) K)
    (off : OffDiagonal l (fun i => (μ i : Measure X).prod (μ i : Measure X)) K K') :
    Integrable K' ((μ' : Measure X).prod (μ' : Measure X)) ∧
      Tendsto (fun i => ∫ z, K i z ∂(μ i : Measure X).prod (μ i : Measure X)) l
        (𝓝 (∫ z, K' z ∂(μ' : Measure X).prod (μ' : Measure X))) := by
  have e (ν : FiniteMeasure X) : difference ν 0 = Weight.positive (ν : Measure X) := rfl
  have h1 := energy_of_weak (p := μ) (q := fun _ => 0) (q' := 0) (K := K) (K' := K') h
    tendsto_const_nhds
    (by simpa only [e, Weight.total_positive] using meas) cont
    (by simpa only [e, Weight.total_positive] using diag)
    (by simpa only [e, Weight.total_positive] using small)
    (by simpa only [e, Weight.total_positive] using off)
  simpa only [e, Weight.total_positive, Weight.energy_positive] using h1

/-- The probability measure version. -/
theorem probability_energy_of_weak [CompactSpace X] [l.NeBot] {μ : ι → ProbabilityMeasure X}
    {μ' : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 μ')) {K : ι → X × X → ℝ} {K' : X × X → ℝ}
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) ((μ i : Measure X).prod (μ i : Measure X)))
    (cont : ContinuousOn K' {z | z.1 ≠ z.2})
    (diag : ∀ᵐ z ∂(μ' : Measure X).prod (μ' : Measure X), z.1 ≠ z.2)
    (small : NearSmall l (fun i => (μ i : Measure X).prod (μ i : Measure X)) K)
    (off : OffDiagonal l (fun i => (μ i : Measure X).prod (μ i : Measure X)) K K') :
    Integrable K' ((μ' : Measure X).prod (μ' : Measure X)) ∧
      Tendsto (fun i => ∫ z, K i z ∂(μ i : Measure X).prod (μ i : Measure X)) l
        (𝓝 (∫ z, K' z ∂(μ' : Measure X).prod (μ' : Measure X))) :=
  positive_energy_of_weak (μ := fun i => (μ i).toFiniteMeasure) (μ' := μ'.toFiniteMeasure)
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mp h)
    meas cont diag small off

/-! ## The kernel and measure estimates in the proof of Lemma 3.3 -/

/-- Off-diagonal continuity on S × S and an inverse-distance upper
bound on the absolute value away from the diagonal. -/
structure LimitKernel {X : Type*} [MetricSpace X] (S : Set X) (C : ℝ)
    (K : X × X → ℝ) : Prop where
  bound : ∀ x ∈ S, ∀ y ∈ S, |K (x, y)| * dist x y ≤ C
  cont : ContinuousOn K ((S ×ˢ S) ∩ {p | p.1 ≠ p.2})

/-- The kernel input, in the form of the free-kernel bounds in Section 3.1.
Here D i is the set of points seen at mesh a i, such as lattice points.
Compactness of the fixed set S is assumed separately in two_limits. -/
structure Kernels {X ι : Type*} [MetricSpace X] (l : Filter ι) (S : Set X) (D : ι → Set X)
    (a : ι → ℝ) (C : ℝ) (K : ι → X × X → ℝ) (K' : X × X → ℝ) : Prop where
  mesh_nonneg : ∀ᶠ i in l, 0 ≤ a i
  mesh : Tendsto a l (𝓝 0)
  inside : ∀ᶠ i in l, D i ⊆ S
  bound : ∀ᶠ i in l, ∀ x ∈ D i, ∀ y ∈ D i, |K i (x, y)| * (dist x y + a i) ≤ C
  uniform : ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 < e → ∀ᶠ i in l, ∀ x ∈ D i, ∀ y ∈ D i,
    r ≤ dist x y → |K i (x, y) - K' (x, y)| ≤ e
  limit : LimitKernel S C K'

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The limiting kernel satisfies the same conditions at mesh zero. -/
theorem LimitKernel.kernels {S : Set X} {C : ℝ} {K : X × X → ℝ} (h : LimitKernel S C K)
    {κ : Type*} (l' : Filter κ) :
    Kernels l' S (fun _ => S) (fun _ => 0) C (fun _ => K) K where
  mesh_nonneg := Eventually.of_forall fun _ => le_rfl
  mesh := tendsto_const_nhds
  inside := Eventually.of_forall fun _ => Subset.rfl
  bound := Eventually.of_forall fun _ x hx y hy => by
    simpa only [add_zero] using h.bound x hx y hy
  uniform := fun _ _ e he => Eventually.of_forall fun _ x _ y _ _ => by
    rw [sub_self, abs_zero]
    exact he.le
  limit := h

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The conditions on the kernels are consistent with a true singularity. The
regularized Coulomb kernels satisfy them on every set, with constant one. -/
theorem coulomb_kernels (S : Set X) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 ≤ a i)
    (mesh : Tendsto a l (𝓝 0)) : Kernels l S (fun _ => S) a 1
      (fun i p => (dist p.1 p.2 + a i)⁻¹) (fun p => (dist p.1 p.2)⁻¹) where
  mesh_nonneg := ha
  mesh := mesh
  inside := Eventually.of_forall fun _ => Subset.rfl
  bound := by
    filter_upwards [ha] with i hi x _ y _
    have h := add_nonneg (dist_nonneg (x := x) (y := y)) hi
    rw [abs_of_nonneg (inv_nonneg.mpr h)]
    exact inv_mul_le_one
  uniform := by
    intro r hr e he
    filter_upwards [ha, mesh.eventually (gt_mem_nhds (by positivity : 0 < e * r ^ 2))]
      with i h1 h2 x _ y _ hd
    have hd0 : 0 < dist x y := hr.trans_le hd
    have hda : 0 < dist x y + a i := by linarith
    have h3 : (dist x y + a i)⁻¹ - (dist x y)⁻¹ = -(a i / ((dist x y + a i) * dist x y)) := by
      field_simp
      ring
    rw [h3, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    refine h2.le.trans (mul_le_mul_of_nonneg_left ?_ he.le)
    rw [pow_two]
    exact mul_le_mul (by linarith) hd hr.le hda.le
  limit :=
    { bound := fun x _ y _ => by
        rw [abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
        exact inv_mul_le_one
      cont := continuous_dist.continuousOn.inv₀ fun p hp => (dist_pos.mpr hp.2).ne' }

/-- The measure input at one mesh, for both parts of the signed weight. -/
structure Controlled {X : Type*} [MetricSpace X] [MeasurableSpace X] (w : Weight X)
    (D : Set X) (A a : ℝ) : Prop where
  carrier : ∀ᵐ x ∂w.total, x ∈ D
  growth : Growth w.total A a

omit [BorelSpace X] [SecondCountableTopology X] in
theorem Controlled.sub {v w : Weight X} {D : Set X} {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : Controlled v D A a) (hw : Controlled w D B a) :
    Controlled (v.sub w) D (A + B) a := by
  constructor
  · rw [Weight.total_sub]
    exact ae_add_measure_iff.mpr ⟨hv.carrier, hw.carrier⟩
  · rw [Weight.total_sub]
    exact hv.growth.add hA hB hw.growth

/-- The zero weight. -/
def zero (X : Type*) [MeasurableSpace X] : Weight X := Weight.positive 0

omit [BorelSpace X] [SecondCountableTopology X] in
theorem controlled_zero (D : Set X) (A a : ℝ) : Controlled (zero X) D A a := by
  constructor
  · rw [zero, Weight.total_positive]
    exact ae_zero.symm ▸ eventually_bot
  · rw [zero, Weight.total_positive]
    intro x r _ _
    exact zero_le

/-- The quadratic energy converges under the geometric and kernel estimates of
the paper. The smallness near the diagonal is proved by dyadic summation.
The two parts of the weights may fail to converge separately. -/
theorem energy_tendsto {w : ι → Weight X} {w' : Weight X} {K : ι → X × X → ℝ}
    {K' : X × X → ℝ} {S : Set X} {D : ι → Set X} {a : ι → ℝ} {A C : ℝ} (hS : IsCompact S)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : Kernels l S D a C K K')
    (hw : ∀ᶠ i in l, Controlled (w i) (D i) A (a i)) (hw' : Controlled w' S A 0)
    (weak : ∀ f : C(X, ℝ), Tendsto (fun i => (w i).eval f) l (𝓝 (w'.eval f)))
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) ((w i).total.prod (w i).total)) :
    Integrable K' (w'.total.prod w'.total) ∧
      (∀ᶠ i in l, Integrable (K i) ((w i).total.prod (w i).total)) ∧
      Tendsto (fun i => (w i).energy (K i)) l (𝓝 (w'.energy K')) := by
  have c : ∀ᶠ i in l, ∀ᵐ x ∂(w i).total, x ∈ S := by
    filter_upwards [hw, ker.inside] with i h1 h2 using h1.carrier.mono fun x hx => h2 hx
  obtain ⟨M, hM⟩ := Growth.mass (X := X) hS.isBounded A
  have mass : ∀ᶠ i in l, (w i).total univ ≤ M := by
    filter_upwards [hw, c, ker.mesh.eventually (gt_mem_nhds one_pos)] with i h1 h2 h3
    exact hM _ _ h3.le h1.growth h2
  have pairs : ∀ᶠ i in l, ∀ᵐ p ∂(w i).total.prod (w i).total, p ∈ D i ×ˢ D i := by
    filter_upwards [hw] with i hi using carrier_prod hi.carrier hi.carrier
  have pairs' := carrier_prod hw'.carrier hw'.carrier
  refine energy_of_small hS c hw'.carrier mass weak meas
    (offdiag_measurable (hS.prod hS) pairs' hw'.growth.offdiag ker.limit.cont) ker.limit.cont
    (near_small hA hC mass ker.mesh_nonneg ker.mesh (hw.mono fun i hi => hi.growth) ?_)
    (near_small_at hA hC hw'.growth ?_) ?_
  · filter_upwards [pairs, ker.bound] with i h1 h2
    exact h1.mono fun p hp => h2 p.1 hp.1 p.2 hp.2
  · exact pairs'.mono fun p hp => ker.limit.bound p.1 hp.1 p.2 hp.2
  · intro r hr e he
    filter_upwards [pairs, ker.uniform r hr e he] with i h1 h2
    exact h1.mono fun p hp hd => h2 p.1 hp.1 p.2 hp.2 hd

/-- On a compact space with p i and q i weakly convergent, all conditions on
the limiting measures follow from those on the approximations. -/
theorem energy_of_growth [CompactSpace X] [l.NeBot] {p q : ι → FiniteMeasure X}
    {p' q' : FiniteMeasure X} (hp : Tendsto p l (𝓝 p')) (hq : Tendsto q l (𝓝 q'))
    {K : ι → X × X → ℝ} {K' : X × X → ℝ} {D : ι → Set X} {a : ι → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : Kernels l univ D a C K K')
    (cp : ∀ᶠ i in l, ∀ᵐ x ∂(p i : Measure X), x ∈ D i)
    (cq : ∀ᶠ i in l, ∀ᵐ x ∂(q i : Measure X), x ∈ D i)
    (gp : ∀ᶠ i in l, Growth (p i : Measure X) A (a i))
    (gq : ∀ᶠ i in l, Growth (q i : Measure X) A (a i))
    (meas : ∀ᶠ i in l, AEStronglyMeasurable (K i)
      ((difference (p i) (q i)).total.prod (difference (p i) (q i)).total)) :
    Integrable K' ((difference p' q').total.prod (difference p' q').total) ∧
      Tendsto (fun i => (difference (p i) (q i)).energy (K i)) l
        (𝓝 ((difference p' q').energy K')) := by
  have limit {m : ι → FiniteMeasure X} {m' : FiniteMeasure X} (h : Tendsto m l (𝓝 m'))
      (g : ∀ᶠ i in l, Growth (m i : Measure X) A (a i)) : Growth (m' : Measure X) A 0 :=
    Growth.of_tendsto hA ker.mesh g (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h)
  have h := energy_tendsto (w := fun i => difference (p i) (q i)) (w' := difference p' q')
    isCompact_univ (add_nonneg hA hA) hC ker ?_
    ⟨Eventually.of_forall mem_univ, (limit hp gp).add hA hA (limit hq gq)⟩
    (fun f => (finite_weak hp f).sub (finite_weak hq f)) meas
  · exact ⟨h.1, h.2.2⟩
  · filter_upwards [cp, cq, gp, gq] with i h1 h2 h3 h4
    exact ⟨ae_add_measure_iff.mpr ⟨h1, h2⟩, h3.add hA hA h4⟩

/-- Two approximations with the same weak limit cancel in energy. No limit
measure is needed, only that the difference of the integrals tends to zero. -/
theorem cancellation {v w : ι → Weight X} {K : ι → X × X → ℝ}
    {K' : X × X → ℝ} {S : Set X} {D : ι → Set X} {a : ι → ℝ} {A C : ℝ} (hS : IsCompact S)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : Kernels l S D a C K K')
    (hv : ∀ᶠ i in l, Controlled (v i) (D i) A (a i))
    (hw : ∀ᶠ i in l, Controlled (w i) (D i) A (a i))
    (weak : ∀ f : C(X, ℝ), Tendsto (fun i => (v i).eval f - (w i).eval f) l (𝓝 0))
    (meas : ∀ᶠ i in l,
      AEStronglyMeasurable (K i) (((v i).sub (w i)).total.prod ((v i).sub (w i)).total)) :
    Tendsto (fun i => ((v i).sub (w i)).energy (K i)) l (𝓝 0) := by
  have h0 : (zero X).energy K' = 0 := by simp [zero, Weight.energy_positive]
  rw [← h0]
  refine (energy_tendsto hS (add_nonneg hA hA) hC ker ?_ (controlled_zero S (A + A) 0) ?_
    meas).2.2
  · filter_upwards [hv, hw] with i h1 h2 using h1.sub hA hA h2
  · intro f
    have h1 : (zero X).eval f = 0 := by simp [zero, Weight.eval_positive]
    rw [h1]
    refine (weak f).congr' ?_
    filter_upwards [hv, hw, ker.inside] with i h2 h3 h4
    exact (Weight.eval_sub
      (integrable_on_carrier hS (h2.carrier.mono fun x hx => h4 hx) f.continuous.continuousOn)
      (integrable_on_carrier hS (h3.carrier.mono fun x hx => h4 hx)
        f.continuous.continuousOn)).symm

/-- The geometric obligations in the proof of Lemma 3.3. Here v i is the
surface weight at mesh a i and v' its limit. Eventually in e, the sampled
smoothing u e i tends weakly to u' e as the mesh tends to zero. The growth
bounds use a common constant, and u' e tends weakly to v'. -/
structure Smoothing {X ι κ : Type*} [MetricSpace X] [MeasurableSpace X] (l : Filter ι)
    (l' : Filter κ) (S : Set X) (D : ι → Set X) (a : ι → ℝ) (A : ℝ) (v : ι → Weight X)
    (v' : Weight X) (u : κ → ι → Weight X) (u' : κ → Weight X) : Prop where
  surface : ∀ᶠ i in l, Controlled (v i) (D i) A (a i)
  surface_limit : Controlled v' S A 0
  sampled : ∀ᶠ e in l', ∀ᶠ i in l, Controlled (u e i) (D i) A (a i)
  smooth : ∀ᶠ e in l', Controlled (u' e) S A 0
  surface_weak : ∀ f : C(X, ℝ), Tendsto (fun i => (v i).eval f) l (𝓝 (v'.eval f))
  sampled_weak : ∀ᶠ e in l', ∀ f : C(X, ℝ),
    Tendsto (fun i => (u e i).eval f) l (𝓝 ((u' e).eval f))
  smooth_weak : ∀ f : C(X, ℝ), Tendsto (fun e => (u' e).eval f) l' (𝓝 (v'.eval f))

/-- The order of limits in Lemma 3.3. Eventually in the smoothing filter,
take the mesh limit at that fixed scale. Then shrink the smoothing scale. -/
theorem two_limits {κ : Type*} {l' : Filter κ} {v : ι → Weight X} {v' : Weight X}
    {u : κ → ι → Weight X} {u' : κ → Weight X} {K : ι → X × X → ℝ} {K' : X × X → ℝ}
    {S : Set X} {D : ι → Set X} {a : ι → ℝ} {A C : ℝ} (hS : IsCompact S)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : Kernels l S D a C K K')
    (geometry : Smoothing l l' S D a A v v' u u')
    (meas : ∀ᶠ e in l', ∀ᶠ i in l,
      AEStronglyMeasurable (K i) (((v i).sub (u e i)).total.prod ((v i).sub (u e i)).total)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l, |((v i).sub (u e i)).energy (K i)| ≤ η := by
  obtain ⟨hv, hv', hu, hu', weak, sampled, smoothing⟩ := geometry
  intro η hη
  have int {w : Weight X} {B b : ℝ} (h : Controlled w S B b) (f : C(X, ℝ)) :
      Integrable f w.total :=
    integrable_on_carrier hS h.carrier f.continuous.continuousOn
  have outer : Tendsto (fun e => (v'.sub (u' e)).energy K') l' (𝓝 0) := by
    refine cancellation hS hA hC (ker.limit.kernels l') (Eventually.of_forall fun _ => hv') hu' ?_ ?_
    · intro f
      simpa only [sub_self] using (tendsto_const_nhds (x := v'.eval f)).sub (smoothing f)
    · filter_upwards [hu'] with e he
      have h1 := hv'.sub hA hA he
      exact offdiag_measurable (hS.prod hS) (carrier_prod h1.carrier h1.carrier)
        h1.growth.offdiag ker.limit.cont
  have outer' := outer.abs
  rw [abs_zero] at outer'
  filter_upwards [outer'.eventually (gt_mem_nhds hη), hu, hu', sampled, meas] with e h1 h2 h3 h4 h5
  have inner : Tendsto (fun i => ((v i).sub (u e i)).energy (K i)) l
      (𝓝 ((v'.sub (u' e)).energy K')) := by
    refine (energy_tendsto hS (add_nonneg hA hA) hC ker ?_ (hv'.sub hA hA h3) ?_ h5).2.2
    · filter_upwards [hv, h2] with i h6 h7 using h6.sub hA hA h7
    · intro f
      rw [Weight.eval_sub (int hv' f) (int h3 f)]
      refine ((weak f).sub (h4 f)).congr' ?_
      filter_upwards [hv, h2, ker.inside] with i h6 h7 h8
      exact (Weight.eval_sub
        (integrable_on_carrier hS (h6.carrier.mono fun x hx => h8 hx) f.continuous.continuousOn)
        (integrable_on_carrier hS (h7.carrier.mono fun x hx => h8 hx)
          f.continuous.continuousOn)).symm
  exact (inner.abs.eventually (gt_mem_nhds h1)).mono fun i hi => hi.le

end Energy

/-! ## Mean-square consequences -/

section MeanSquare
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second moment, as an extended nonnegative integral. -/
def meanSquare (P : Measure Ω) (f : Ω → ℝ) : ℝ≥0∞ := ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P

theorem eLpNorm_sq {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = meanSquare P f := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa [meanSquare] using h

theorem eLpNorm_zero_of_meanSquare {κ : Type*} {l : Filter κ} {P : Measure Ω}
    {f : κ → Ω → ℝ} (hf : ∀ᶠ e in l, AEStronglyMeasurable (f e) P)
    (h : Tendsto (fun e => meanSquare P (f e)) l (𝓝 0)) :
    Tendsto (fun e => eLpNorm (f e) 2 P) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro e he
  filter_upwards [h (e ^ 2) (ENNReal.pow_pos he 2), hf] with i h1 h2
  rw [← eLpNorm_sq h2] at h1
  by_contra hn
  exact absurd h1 (not_le.mpr (ENNReal.pow_lt_pow_left two_ne_zero (not_le.mp hn)))

/-- Chebyshev's inequality in the form used for convergence in probability. -/
theorem chebyshev {P : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f P) {d : ℝ} (hd : 0 < d) :
    P {ω | d ≤ |f ω|} ≤ meanSquare P f / ENNReal.ofReal (d ^ 2) := by
  have hp : 0 < d ^ 2 := by positivity
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hp).ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hf.eNorm.pow_const 2) (ENNReal.ofReal (d ^ 2)))
  gcongr with ω
  intro h
  rw [ENNReal.ofReal_pow hd.le, Real.eNorm_eq_ofReal_abs]
  gcongr

/-- Second moments pass to a weak limit as an upper bound. In the paper this
transfers the lattice energy estimate to the continuum field. -/
theorem second_moment_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ} (h : Tendsto ν l (𝓝 ν'))
    {E : ι → ℝ} {E' : ℝ} (hE : Tendsto E l (𝓝 E'))
    (bound : ∀ᶠ i in l, meanSquare (ν i : Measure ℝ) id ≤ ENNReal.ofReal (E i)) :
    meanSquare (ν' : Measure ℝ) id ≤ ENNReal.ofReal E' := by
  have sq (y : ℝ) : ‖id y‖ₑ ^ 2 = ENNReal.ofReal (y ^ 2) := by
    rw [id, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  unfold meanSquare at *
  simp only [sq] at *
  let g : ℕ → ℝ → ℝ := fun n y => min (y ^ 2) n
  have g0 (n y) : 0 ≤ g n y := le_min (sq_nonneg y) (Nat.cast_nonneg n)
  let G : ℕ → BoundedContinuousFunction ℝ ℝ := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup (g n) (by fun_prop) n
      (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (g0 n y)]; exact min_le_right _ _)
  have G0 (n y) : 0 ≤ G n y := g0 n y
  have step (n : ℕ) : ∫⁻ y, ENNReal.ofReal (g n y) ∂(ν' : Measure ℝ) ≤ ENNReal.ofReal E' := by
    have h1 : ∫ y, G n y ∂(ν' : Measure ℝ) ≤ max E' 0 := by
      refine le_of_tendsto_of_tendsto
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (G n))
        (hE.max tendsto_const_nhds) ?_
      filter_upwards [bound] with i hi
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (G0 n))
        ((G n).integrable _).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
      exact hi.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    change ∫⁻ y, ENNReal.ofReal (G n y) ∂(ν' : Measure ℝ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((G n).integrable _) (Eventually.of_forall (G0 n))]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rcases le_total E' 0 with h2 | h2
    · rw [max_eq_right h2, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h2]
    · rw [max_eq_left h2]
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_) step
  · exact (ENNReal.continuous_ofReal.comp (G n).continuous).measurable.aemeasurable
  · exact Eventually.of_forall fun y m n hmn =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn))
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (y ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [g]
    rw [min_eq_left (hN.trans (by exact_mod_cast hn))]

/-- The mean-square prediction estimate after both limits. Given the energy
bound for the lattice field, the error between the sampled trace and its
smoothed prediction is small, first in the mesh and then in the scale. -/
theorem meanSquare_two_limits {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y : ∀ i, Ω i → ℝ} {Z : κ → ∀ i, Ω i → ℝ} {B : ℝ} (hB : 0 ≤ B) {E : κ → ι → ℝ}
    (l2 : ∀ᶠ e in l', ∀ᶠ i in l,
      meanSquare (P i) (fun ω => Y i ω - Z e i ω) ≤ ENNReal.ofReal (B * E e i))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l, |E e i| ≤ η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l,
      meanSquare (P i) (fun ω => Y i ω - Z e i ω) ≤ ENNReal.ofReal η := by
  intro η hη
  filter_upwards [l2, small (η / (B + 1)) (by positivity)] with e h1 h2
  filter_upwards [h1, h2] with i h3 h4
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    B * E e i ≤ B * (η / (B + 1)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) hB
    _ = η * (B / (B + 1)) := by ring
    _ ≤ η := mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))

/-- The same error tends to zero in probability in the same order of limits. -/
theorem probability_two_limits {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {R : κ → ∀ i, Ω i → ℝ} (meas : ∀ e i, AEMeasurable (R e i) (P i))
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l,
      meanSquare (P i) (R e i) ≤ ENNReal.ofReal η) :
    ∀ d : ℝ, 0 < d → ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l,
      P i {ω | d ≤ |R e i ω|} ≤ ENNReal.ofReal η := by
  intro d hd η hη
  have hp : 0 < d ^ 2 := by positivity
  filter_upwards [small (η * d ^ 2) (by positivity)] with e he
  filter_upwards [he] with i hi
  refine (chebyshev (meas e i) hd).trans ?_
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hη.le]
  exact hi

/-- A family with vanishing mutual mean-square errors has an L² limit. -/
theorem l2_complete {κ : Type*} {l : Filter κ} [l.NeBot] {P : Measure Ω} {Z : κ → Ω → ℝ}
    (hZ : ∀ e, MemLp (Z e) 2 P)
    (h : Tendsto (fun p : κ × κ => meanSquare P (fun ω => Z p.1 ω - Z p.2 ω)) (l ×ˢ l) (𝓝 0)) :
    ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ Tendsto (fun e => eLpNorm (Z e - Y) 2 P) l (𝓝 0) := by
  have h1 : Tendsto (fun p : κ × κ => eLpNorm (Z p.1 - Z p.2) 2 P) (l ×ˢ l) (𝓝 0) :=
    eLpNorm_zero_of_meanSquare (Eventually.of_forall fun p => ((hZ p.1).sub (hZ p.2)).aestronglyMeasurable) h
  let F : κ → Lp ℝ 2 P := fun e => (hZ e).toLp (Z e)
  have hC : Cauchy (map F l) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun p => ?_
    simp only [F, Function.comp, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  obtain ⟨G, hG⟩ := cauchy_map_iff_exists_tendsto.mp hC
  refine ⟨G, Lp.memLp G, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ G (Lp.memLp G)).mp ?_⟩
  rwa [Lp.toLp_coeFn]

/-- It suffices that the second moments are eventually finite. -/
theorem l2_complete_eventually {κ : Type*} {l : Filter κ} [l.NeBot] {P : Measure Ω}
    {Z : κ → Ω → ℝ} (hZ : ∀ᶠ e in l, MemLp (Z e) 2 P)
    (h : Tendsto (fun p : κ × κ => meanSquare P (fun ω => Z p.1 ω - Z p.2 ω)) (l ×ˢ l) (𝓝 0)) :
    ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ Tendsto (fun e => eLpNorm (Z e - Y) 2 P) l (𝓝 0) := by
  classical
  let W : κ → Ω → ℝ := fun e => if MemLp (Z e) 2 P then Z e else 0
  have good (e) (he : MemLp (Z e) 2 P) : W e = Z e := ite_eq_left he
  have hW (e) : MemLp (W e) 2 P := by
    by_cases he : MemLp (Z e) 2 P
    · rw [good e he]
      exact he
    · have h0 : W e = 0 := ite_eq_right he
      rw [h0]
      exact MemLp.zero
  obtain ⟨Y, hY, lim⟩ := l2_complete hW (h.congr' (by
    filter_upwards [hZ.prod_inl l, hZ.prod_inr l] with p h1 h2
    rw [good _ h1, good _ h2]))
  refine ⟨Y, hY, lim.congr' ?_⟩
  filter_upwards [hZ] with e he
  rw [good e he]

/-- A second family close to the first in mean square has the same limit. -/
theorem l2_same_limit {κ κ' : Type*} {l : Filter κ} {l' : Filter κ'} [l.NeBot]
    {P : Measure Ω} {Z : κ → Ω → ℝ} {Z' : κ' → Ω → ℝ} {Y : Ω → ℝ}
    (hZ : ∀ e, AEStronglyMeasurable (Z e) P) (hZ' : ∀ e, AEStronglyMeasurable (Z' e) P)
    (lim : Tendsto (fun e => eLpNorm (Z e - Y) 2 P) l (𝓝 0))
    (h : Tendsto (fun p : κ' × κ => meanSquare P (fun ω => Z' p.1 ω - Z p.2 ω))
      (l' ×ˢ l) (𝓝 0)) :
    Tendsto (fun e => eLpNorm (Z' e - Y) 2 P) l' (𝓝 0) := by
  have h1 : Tendsto (fun p : κ' × κ => eLpNorm (Z' p.1 - Z p.2) 2 P) (l' ×ˢ l) (𝓝 0) :=
    eLpNorm_zero_of_meanSquare (Eventually.of_forall fun p => (hZ' p.1).sub (hZ p.2)) h
  rw [ENNReal.tendsto_nhds_zero] at h1 lim ⊢
  intro e he
  have h2 := (h1 (e / 2) (ENNReal.half_pos he.ne')).curry
  filter_upwards [h2] with j hj
  obtain ⟨k, h3, h4⟩ := (hj.and (lim (e / 2) (ENNReal.half_pos he.ne'))).exists
  have h5 : Z' j - Y = (Z' j - Z k) + (Z k - Y) := by abel
  rw [h5]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add h3 h4).trans_eq (ENNReal.add_halves e))

end MeanSquare

/-! ## Densities and finite sums -/

section Density
variable {X : Type*} [MeasurableSpace X]

/-- The signed weight g dτ. -/
def density (τ : Measure X) (g : X → ℝ) (hg : Integrable g τ) : Weight X :=
  ⟨τ.withDensity (fun x => ENNReal.ofReal (g x)),
    τ.withDensity (fun x => ENNReal.ofReal (-g x)),
    isFiniteMeasure_withDensity_ofReal hg.2, isFiniteMeasure_withDensity_ofReal hg.neg.2⟩

theorem ofReal_parts (x : ℝ) : ENNReal.ofReal x + ENNReal.ofReal (-x) = ‖x‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 x with h | h
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [ENNReal.ofReal_of_nonpos h, zero_add, abs_of_nonpos h]

theorem ofReal_product (x y : ℝ) : ENNReal.ofReal x * ENNReal.ofReal y +
    ENNReal.ofReal (-x) * ENNReal.ofReal (-y) = ENNReal.ofReal (x * y) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), zero_mul, add_zero, ENNReal.ofReal_mul hx]
  · rw [ENNReal.ofReal_of_nonpos hy, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), mul_zero,
      zero_mul, add_zero, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy)]
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy), mul_zero,
      zero_mul, add_zero, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy)]
  · rw [ENNReal.ofReal_of_nonpos hx, zero_mul, zero_add,
      ← ENNReal.ofReal_mul (neg_nonneg.mpr hx), neg_mul_neg]

theorem density_total {τ : Measure X} {g : X → ℝ} (hg : Integrable g τ) (hm : Measurable g) :
    (density τ g hg).total = τ.withDensity (fun x => ‖g x‖ₑ) := by
  unfold Weight.total density
  rw [← withDensity_add_left hm.ennreal_ofReal]
  congr 1
  funext x
  exact ofReal_parts (g x)

theorem density_eval {τ : Measure X} {g f : X → ℝ} (hg : Integrable g τ) (hm : Measurable g)
    (hf : AEStronglyMeasurable f τ) (hgf : Integrable (fun x => g x * f x) τ) :
    (density τ g hg).eval f = ∫ x, g x * f x ∂τ := by
  have small (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ x, |h x| ≤ |x|) :
      Integrable (fun x => h (g x) * f x) τ := by
    refine hgf.mono ((hh.comp hm).aestronglyMeasurable.mul hf) (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  have h1 := small (fun x => max x 0) (measurable_id.max measurable_const) (fun x => by
    rcases le_total 0 x with h | h
    · simp only [max_eq_left h, le_refl]
    · simp only [max_eq_right h, abs_zero, abs_nonneg])
  have h2 := small (fun x => max (-x) 0) (measurable_neg.max measurable_const) (fun x => by
    rcases le_total 0 x with h | h
    · simp only [max_eq_right (neg_nonpos.mpr h), abs_zero, abs_nonneg]
    · simp only [max_eq_left (neg_nonneg.mpr h), abs_neg, le_refl])
  have m2 : Measurable fun x => ENNReal.ofReal (-g x) := hm.neg.ennreal_ofReal
  change (∫ x, f x ∂τ.withDensity (fun x => ENNReal.ofReal (g x))) -
    ∫ x, f x ∂τ.withDensity (fun x => ENNReal.ofReal (-g x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ m2.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← sub_mul, max_comm (g x), max_comm (-g x)]
  congr 1
  rcases le_total 0 (g x) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The product of two density weights is the density weight of the product. -/
theorem density_prod {τ : Measure X} [SFinite τ] {g : X → ℝ} (hg : Integrable g τ)
    (hm : Measurable g) (hgg : Integrable (fun p : X × X => g p.1 * g p.2) (τ.prod τ)) :
    (density τ g hg).prod (density τ g hg) =
      density (τ.prod τ) (fun p => g p.1 * g p.2) hgg := by
  have m1 := hm.ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (-g x) := hm.neg.ennreal_ofReal
  have p1 : Measurable fun p : X × X => ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2) :=
    (m1.comp measurable_fst).mul (m1.comp measurable_snd)
  have p2 : Measurable fun p : X × X => ENNReal.ofReal (g p.1) * ENNReal.ofReal (-g p.2) :=
    (m1.comp measurable_fst).mul (m2.comp measurable_snd)
  have h1 : ((density τ g hg).prod (density τ g hg)).pos =
      (density (τ.prod τ) (fun p => g p.1 * g p.2) hgg).pos := by
    change (τ.withDensity _).prod (τ.withDensity _) + (τ.withDensity _).prod (τ.withDensity _) = _
    rw [prod_withDensity m1 m1, prod_withDensity m2 m2,
      ← withDensity_add_left p1]
    exact congrArg _ (funext fun p => ofReal_product _ _)
  have h2 : ((density τ g hg).prod (density τ g hg)).neg =
      (density (τ.prod τ) (fun p => g p.1 * g p.2) hgg).neg := by
    change (τ.withDensity _).prod (τ.withDensity _) + (τ.withDensity _).prod (τ.withDensity _) = _
    rw [prod_withDensity m1 m2, prod_withDensity m2 m1,
      ← withDensity_add_left p2]
    refine congrArg _ (funext fun p => ?_)
    have := ofReal_product (g p.1) (-g p.2)
    rw [neg_neg, mul_neg] at this
    exact this
  cases h3 : (density τ g hg).prod (density τ g hg)
  cases h4 : density (τ.prod τ) (fun p => g p.1 * g p.2) hgg
  rw [h3, h4] at h1 h2
  cases h1
  cases h2
  rfl

/-- The energy of a density is the double integral printed in the paper. -/
theorem density_energy {τ : Measure X} [SFinite τ] {g : X → ℝ} (hg : Integrable g τ)
    (hm : Measurable g) {K : X × X → ℝ} (hK : AEStronglyMeasurable K (τ.prod τ))
    (hi : Integrable (fun p : X × X => g p.1 * g p.2 * K p) (τ.prod τ)) :
    (density τ g hg).energy K = ∫ p, g p.1 * g p.2 * K p ∂τ.prod τ := by
  have hgg : Integrable (fun p : X × X => g p.1 * g p.2) (τ.prod τ) := hg.mul_prod hg
  rw [Weight.energy, density_prod hg hm hgg]
  exact density_eval hgg ((hm.comp measurable_fst).mul (hm.comp measurable_snd)) hK hi

/-- The row estimate controls the quadratic form in L² of the surface. -/
theorem schur {τ : Measure X} [SFinite τ] {K : X × X → ℝ}
    (hK : AEStronglyMeasurable K (τ.prod τ)) {g : X → ℝ} (hm : Measurable g) {R : ℝ≥0∞}
    (row : ∀ᵐ x ∂τ, ∫⁻ y, ‖K (x, y)‖ₑ ∂τ ≤ R) (col : ∀ᵐ y ∂τ, ∫⁻ x, ‖K (x, y)‖ₑ ∂τ ≤ R) :
    ∫⁻ p, ‖g p.1 * g p.2 * K p‖ₑ ∂τ.prod τ ≤ R * meanSquare τ g := by
  have hk : AEMeasurable (fun p => ‖K p‖ₑ) (τ.prod τ) := hK.eNorm
  have m1 : Measurable fun p : X × X => ‖g p.1‖ₑ ^ 2 := (hm.comp measurable_fst).eNorm.pow_const 2
  have m2 : Measurable fun p : X × X => ‖g p.2‖ₑ ^ 2 := (hm.comp measurable_snd).eNorm.pow_const 2
  have mg : Measurable fun x => ‖g x‖ₑ ^ 2 := hm.eNorm.pow_const 2
  have q1 : AEMeasurable (fun p : X × X => ‖g p.1‖ₑ ^ 2 * ‖K p‖ₑ) (τ.prod τ) :=
    m1.aemeasurable.mul hk
  have q2 : AEMeasurable (fun p : X × X => ‖g p.2‖ₑ ^ 2 * ‖K p‖ₑ) (τ.prod τ) :=
    m2.aemeasurable.mul hk
  have amgm (p : X × X) : ‖g p.1 * g p.2 * K p‖ₑ ≤
      2⁻¹ * (‖g p.1‖ₑ ^ 2 * ‖K p‖ₑ) + 2⁻¹ * (‖g p.2‖ₑ ^ 2 * ‖K p‖ₑ) := by
    have half : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [half, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_nonneg (sq_nonneg (|g p.1| - |g p.2|)) (abs_nonneg (K p))]
  have left : ∫⁻ p, ‖g p.1‖ₑ ^ 2 * ‖K p‖ₑ ∂τ.prod τ ≤ R * meanSquare τ g := by
    rw [lintegral_prod _ q1, meanSquare, ← lintegral_const_mul _ mg]
    refine lintegral_mono_ae ?_
    filter_upwards [row] with x hx
    rw [lintegral_const_mul' _ _ (by finiteness), mul_comm]
    gcongr
  have right : ∫⁻ p, ‖g p.2‖ₑ ^ 2 * ‖K p‖ₑ ∂τ.prod τ ≤ R * meanSquare τ g := by
    rw [lintegral_prod_symm _ q2, meanSquare, ← lintegral_const_mul _ mg]
    refine lintegral_mono_ae ?_
    filter_upwards [col] with y hy
    rw [lintegral_const_mul' _ _ (by finiteness), mul_comm]
    gcongr
  calc
    _ ≤ ∫⁻ p, (2⁻¹ * (‖g p.1‖ₑ ^ 2 * ‖K p‖ₑ) + 2⁻¹ * (‖g p.2‖ₑ ^ 2 * ‖K p‖ₑ)) ∂τ.prod τ :=
      lintegral_mono amgm
    _ = 2⁻¹ * (∫⁻ p, ‖g p.1‖ₑ ^ 2 * ‖K p‖ₑ ∂τ.prod τ) +
        2⁻¹ * ∫⁻ p, ‖g p.2‖ₑ ^ 2 * ‖K p‖ₑ ∂τ.prod τ := by
      rw [lintegral_add_left' (q1.const_mul _),
        lintegral_const_mul'' _ q1,
        lintegral_const_mul'' _ q2]
    _ ≤ 2⁻¹ * (R * meanSquare τ g) + 2⁻¹ * (R * meanSquare τ g) := by gcongr
    _ = R * meanSquare τ g := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Finitely many signed atoms, for instance weights on lattice points. -/
def atoms {I : Type*} [Fintype I] (z : I → X) (α : I → ℝ) : Weight X :=
  ⟨∑ i, ENNReal.ofReal (α i) • Measure.dirac (z i),
    ∑ i, ENNReal.ofReal (-α i) • Measure.dirac (z i),
    ⟨by simp⟩, ⟨by simp⟩⟩

variable [MeasurableSingletonClass X]

theorem atoms_eval {I : Type*} [Fintype I] (z : I → X) (α : I → ℝ) (f : X → ℝ) :
    (atoms z α).eval f = ∑ i, α i * f (z i) := by
  have int (c : ℝ≥0∞) (hc : c ≠ ⊤) (x : X) : Integrable f (c • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure hc
  unfold Weight.eval atoms
  rw [integral_finsetSum_measure (fun i _ => int _ ENNReal.ofReal_ne_top _),
    integral_finsetSum_measure (fun i _ => int _ ENNReal.ofReal_ne_top _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', smul_eq_mul, smul_eq_mul, ← sub_mul]
  congr 1
  rcases le_total 0 (α i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

omit [MeasurableSingletonClass X] in
theorem dirac_sums {I : Type*} [Fintype I] (z : I → X) {c d : I → ℝ≥0∞} (hc : ∀ i, c i ≠ ⊤)
    (hd : ∀ i, d i ≠ ⊤) : (∑ i, c i • Measure.dirac (z i)).prod (∑ i, d i • Measure.dirac (z i)) =
      ∑ p : I × I, (c p.1 * d p.2) • Measure.dirac (z p.1, z p.2) := by
  have h1 : IsFiniteMeasure (∑ i, c i • Measure.dirac (z i)) :=
    ⟨by simpa using fun i => (hc i).lt_top⟩
  have h2 : IsFiniteMeasure (∑ i, d i • Measure.dirac (z i)) :=
    ⟨by simpa using fun i => (hd i).lt_top⟩
  refine Measure.prod_eq fun s t _ _ => ?_
  simp only [← Measure.dirac_prod_dirac, sum_apply, smul_apply, Measure.prod_prod, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For lattice weights the energy is the double sum in the trace estimate. -/
theorem atoms_energy {I : Type*} [Fintype I] (z : I → X) (α : I → ℝ) (K : X × X → ℝ) :
    (atoms z α).energy K = ∑ i, ∑ j, α i * K (z i, z j) * α j := by
  have top (x : ℝ) : ENNReal.ofReal x ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : (atoms z α).energy K =
      (atoms (fun p : I × I => (z p.1, z p.2)) (fun p => α p.1 * α p.2)).eval K := by
    have h1 : (atoms z α).pos.prod (atoms z α).pos + (atoms z α).neg.prod (atoms z α).neg =
        (atoms (fun p : I × I => (z p.1, z p.2)) (fun p => α p.1 * α p.2)).pos := by
      simp only [atoms]
      rw [dirac_sums z (fun i => top _) (fun i => top _),
        dirac_sums z (fun i => top _) (fun i => top _), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [← add_smul, ofReal_product]
    have h2 : (atoms z α).pos.prod (atoms z α).neg + (atoms z α).neg.prod (atoms z α).pos =
        (atoms (fun p : I × I => (z p.1, z p.2)) (fun p => α p.1 * α p.2)).neg := by
      simp only [atoms]
      rw [dirac_sums z (fun i => top _) (fun i => top _),
        dirac_sums z (fun i => top _) (fun i => top _), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := ofReal_product (α p.1) (-α p.2)
      rw [neg_neg, mul_neg] at this
      rw [← add_smul, this]
    unfold Weight.energy Weight.eval Weight.prod
    simp only
    rw [h1, h2]
  rw [e, atoms_eval, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Density

/-! ## Densities on a compact set, and the trace of the project -/

section Forms
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- At mesh zero the kernel is measurable and has finite absolute energy. -/
theorem Controlled.integrable {w : Weight X} {S : Set X} {A C : ℝ} {K : X × X → ℝ}
    (hS : IsCompact S) (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : LimitKernel S C K)
    (hw : Controlled w S A 0) : Integrable K (w.total.prod w.total) :=
  (energy_tendsto (l := (atTop : Filter ℕ)) (w := fun _ => w) (w' := w) hS hA hC
    (ker.kernels atTop) (Eventually.of_forall fun _ => hw) hw (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => offdiag_measurable (hS.prod hS)
      (carrier_prod hw.carrier hw.carrier) hw.growth.offdiag ker.cont)).1

omit [SecondCountableTopology X] in
/-- Growth and support of a density, stated directly for the function. -/
theorem density_controlled {τ : Measure X} {g : X → ℝ} (hg : Integrable g τ)
    (hm : Measurable g) {S : Set X} {A a : ℝ} (hS : ∀ᵐ x ∂τ, g x ≠ 0 → x ∈ S)
    (grow : ∀ x r, a ≤ r → 0 < r → ∫⁻ y in Metric.ball x r, ‖g y‖ₑ ∂τ ≤
      ENNReal.ofReal (A * r ^ 2)) : Controlled (density τ g hg) S A a := by
  constructor
  · rw [density_total hg hm, ae_withDensity_iff hm.eNorm]
    filter_upwards [hS] with x hx h
    exact hx (eNorm_ne_zero.mp h)
  · intro x r h1 h2
    rw [density_total hg hm, withDensity_apply _ Metric.isOpen_ball.measurableSet]
    exact grow x r h1 h2

/-- The energy of a density supported in S is the printed double integral. -/
theorem density_energy_on {τ : Measure X} [SFinite τ] (null : ∀ x, τ {x} = 0) {g : X → ℝ}
    (hg : Integrable g τ) (hm : Measurable g) {S : Set X} {A C : ℝ} {K : X × X → ℝ}
    (hS : IsCompact S) (hA : 0 ≤ A) (hC : 0 ≤ C) (ker : LimitKernel S C K)
    (supp : ∀ᵐ x ∂τ, g x ≠ 0 → x ∈ S) (hw : Controlled (density τ g hg) S A 0) :
    (density τ g hg).energy K = ∫ p, g p.1 * g p.2 * K p ∂τ.prod τ := by
  have hSS := (hS.prod hS).measurableSet
  let K₁ := (S ×ˢ S).indicator K
  have hK₁ : AEStronglyMeasurable K₁ (τ.prod τ) := by
    rw [aestronglyMeasurable_indicator_iff hSS]
    exact offdiag_measurable (hS.prod hS) (ae_restrict_mem hSS)
      (ae_restrict_of_ae (offdiag_of_null null)) ker.cont
  have hgg : Integrable (fun p : X × X => g p.1 * g p.2) (τ.prod τ) := hg.mul_prod hg
  have mgg : Measurable (fun p : X × X => g p.1 * g p.2) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hae : K =ᵐ[((density τ g hg).prod (density τ g hg)).total] K₁ := by
    rw [Weight.total_prod]
    filter_upwards [carrier_prod hw.carrier hw.carrier] with p hp
    exact (indicator_of_mem hp K).symm
  have h1 : Integrable K₁ ((density τ g hg).prod (density τ g hg)).total := by
    refine Integrable.congr ?_ hae
    rw [Weight.total_prod]
    exact hw.integrable hS hA hC ker
  rw [density_prod hg hm hgg, density_total hgg mgg,
    integrable_withDensity_iff_integrable_smul' mgg.eNorm
      (Eventually.of_forall fun _ => by finiteness)] at h1
  have h2 : Integrable (fun p : X × X => g p.1 * g p.2 * K₁ p) (τ.prod τ) := by
    refine h1.mono (mgg.aestronglyMeasurable.mul hK₁) (Eventually.of_forall fun p => ?_)
    rw [toReal_eNorm, norm_smul, norm_norm, norm_mul (g p.1 * g p.2)]
  have h3 : (density τ g hg).energy K = (density τ g hg).energy K₁ :=
    Weight.eval_congr_ae hae
  rw [h3, density_energy hg hm hK₁ h2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae supp,
    Measure.quasiMeasurePreserving_snd.ae supp] with p hp1 hp2
  by_cases h : p ∈ S ×ˢ S
  · simp only [K₁, indicator_of_mem h]
  · have : g p.1 * g p.2 = 0 := by
      by_contra hne
      exact h ⟨hp1 (left_ne_zero_of_mul hne), hp2 (right_ne_zero_of_mul hne)⟩
    rw [this, zero_mul, zero_mul]

/-- The bounded row integrals give the L² bound for the limiting quadratic
form. The constant is explicit in terms of growth, kernel and diameter. -/
theorem form_bound {τ : Measure X} [SFinite τ] {S : Set X} {A C r : ℝ} {K : X × X → ℝ}
    (hS : IsCompact S) (hc : ∀ᵐ x ∂τ, x ∈ S) (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 < r)
    (grow : Growth τ A 0) (ker : LimitKernel S C K) (diam : ∀ x ∈ S, ∀ y ∈ S, dist x y < r)
    {g : X → ℝ} (hm : Measurable g) (hg : Integrable (fun x => g x ^ 2) τ) :
    |∫ p, g p.1 * g p.2 * K p ∂τ.prod τ| ≤ 8 * C * A * r * ∫ x, g x ^ 2 ∂τ := by
  have hK := offdiag_measurable (hS.prod hS) (carrier_prod hc hc) grow.offdiag ker.cont
  have row (k : X → ℝ) (x : X) (hx : x ∈ S) (hk : ∀ y ∈ S, |k y| * dist x y ≤ C) :
      ∫⁻ y, ‖k y‖ₑ ∂τ ≤ ENNReal.ofReal (8 * C * A * r) := by
    have hb : ∀ᵐ y ∂τ, y ∈ Metric.ball x r := by
      filter_upwards [hc] with y hy
      rw [Metric.mem_ball, dist_comm]
      exact diam x hx y hy
    have h1 := dyadic_row (μ := τ) (k := k) hA hC le_rfl hr hr.le
      (fun t h2 h3 _ => grow x t h2 h3) (by
        filter_upwards [hc] with y hy
        rw [add_zero]
        exact hk y hy)
    rwa [Measure.restrict_eq_self_of_ae_mem hb] at h1
  have h := schur hK hm (R := ENNReal.ofReal (8 * C * A * r))
    (hc.mono fun x hx => row (fun y => K (x, y)) x hx fun y hy => ker.bound x hx y hy)
    (hc.mono fun y hy => row (fun x => K (x, y)) y hy fun x hx => by
      rw [dist_comm]
      exact ker.bound x hx y hy)
  have hi : 0 ≤ ∫ x, g x ^ 2 ∂τ := integral_nonneg fun x => sq_nonneg _
  have hsq : meanSquare τ g = ENNReal.ofReal (∫ x, g x ^ 2 ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hsq, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa only [ofReal_norm] using h))

end Forms

/-! ## The lattice estimate of Lemma 3.3 -/

section Lattice
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem atoms_total {I : Type*} [Fintype I] (z : I → X) (α : I → ℝ) :
    (atoms z α).total = ∑ i, ‖α i‖ₑ • Measure.dirac (z i) := by
  simp only [Weight.total, atoms, ← Finset.sum_add_distrib, ← add_smul, ofReal_parts]

/-- Every kernel is integrable for finitely many atoms. -/
theorem atoms_integrable {I : Type*} [Fintype I] (z : I → X) (α β : I → ℝ)
    (K : X × X → ℝ) :
    Integrable K (((atoms z α).total + (atoms z β).total).prod
      ((atoms z α).total + (atoms z β).total)) := by
  have h : (atoms z α).total + (atoms z β).total =
      ∑ i, (‖α i‖ₑ + ‖β i‖ₑ) • Measure.dirac (z i) := by
    simp only [atoms_total, ← Finset.sum_add_distrib, ← add_smul]
  have top (i) : ‖α i‖ₑ + ‖β i‖ₑ ≠ ⊤ := by finiteness
  rw [h, dirac_sums z top top, integrable_finsetSum_measure]
  intro p _
  exact (integrable_dirac (by finiteness)).smul_measure (ENNReal.mul_ne_top (top _) (top _))

/-- Subtracting weights agrees with subtracting coefficients in the energy. -/
theorem atoms_sub_energy {I : Type*} [Fintype I] (z : I → X) (α β : I → ℝ)
    (K : X × X → ℝ) :
    ((atoms z α).sub (atoms z β)).energy K = (atoms z (fun i => α i - β i)).energy K := by
  have parts (x y : ℝ) : ENNReal.ofReal x + ENNReal.ofReal (-y) + ENNReal.ofReal (-(x - y)) =
      ENNReal.ofReal (x - y) + (ENNReal.ofReal (-x) + ENNReal.ofReal y) := by
    have top (t : ℝ) : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (top _), ENNReal.toReal_add (top _) (top _),
      ENNReal.toReal_add (top _) (by finiteness), ENNReal.toReal_add (top _) (top _)]
    simp only [ENNReal.toReal_ofReal']
    have h (t : ℝ) : max t 0 - max (-t) 0 = t := by
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    linarith [h x, h y, h (x - y)]
  refine Weight.energy_congr ?_ ?_
  · simp only [Weight.sub, atoms, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [parts]
  · have h : ((atoms z α).sub (atoms z β)).total + (atoms z (fun i => α i - β i)).total =
        ∑ i, (‖α i‖ₑ + ‖β i‖ₑ + ‖α i - β i‖ₑ) • Measure.dirac (z i) := by
      simp only [Weight.total_sub, atoms_total, ← Finset.sum_add_distrib, ← add_smul]
    have top (i) : ‖α i‖ₑ + ‖β i‖ₑ + ‖α i - β i‖ₑ ≠ ⊤ := by finiteness
    rw [h, dirac_sums z top top, integrable_finsetSum_measure]
    intro p _
    exact (integrable_dirac (by finiteness)).smul_measure (ENNReal.mul_ne_top (top _) (top _))

/-- The lattice trace is predicted by the sampled smoothings, in mean square
and in probability, first as the mesh tends to zero and then as the smoothing
scale does. The spins φ satisfy the quadratic bound displayed in the paper for
all signed weights. The kernel and surface estimates are separate obligations
in `Kernels` and `Smoothing`. -/
theorem lattice_prediction {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {I : ι → Type*}
    [∀ i, Fintype (I i)] {z : ∀ i, I i → X} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {φ : ∀ i, I i → Ω i → ℝ} (measurable : ∀ i x, Measurable (φ i x))
    {K : ι → X × X → ℝ} {K' : X × X → ℝ} {S : Set X} {D : ι → Set X} {a : ι → ℝ}
    {A B C : ℝ} (hS : IsCompact S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ker : Kernels l S D a C K K')
    (field : ∀ᶠ i in l, ∀ α : I i → ℝ, meanSquare (P i) (fun ω => ∑ x, α x * φ i x ω) ≤
      ENNReal.ofReal (B * ∑ x, ∑ y, α x * K i (z i x, z i y) * α y))
    {s : ∀ i, I i → ℝ} {b : κ → ∀ i, I i → ℝ} {v' : Weight X} {u' : κ → Weight X}
    (geometry : Smoothing l l' S D a A (fun i => atoms (z i) (s i)) v'
      (fun e i => atoms (z i) (b e i)) u') :
    (∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l,
      meanSquare (P i) (fun ω => ∑ x, s i x * φ i x ω - ∑ x, b e i x * φ i x ω) ≤
        ENNReal.ofReal η) ∧
    ∀ d : ℝ, 0 < d → ∀ η : ℝ, 0 < η → ∀ᶠ e in l', ∀ᶠ i in l,
      P i {ω | d ≤ |∑ x, s i x * φ i x ω - ∑ x, b e i x * φ i x ω|} ≤ ENNReal.ofReal η := by
  have energies := two_limits hS hA hC ker geometry (Eventually.of_forall fun e =>
    Eventually.of_forall fun i => by
      rw [Weight.total_sub]
      exact (atoms_integrable (z i) (s i) (b e i) (K i)).aestronglyMeasurable)
  have mean := meanSquare_two_limits (P := P) (Y := fun i ω => ∑ x, s i x * φ i x ω)
    (Z := fun e i ω => ∑ x, b e i x * φ i x ω) hB (Eventually.of_forall fun e => by
      filter_upwards [field] with i hi
      have h := hi (fun x => s i x - b e i x)
      rw [← atoms_energy, ← atoms_sub_energy] at h
      simpa only [sub_mul, Finset.sum_sub_distrib] using h) energies
  refine ⟨mean, probability_two_limits (R := fun e i ω => ∑ x, s i x * φ i x ω -
    ∑ x, b e i x * φ i x ω) (fun e i => Measurable.aemeasurable ?_) mean⟩
  exact (Finset.measurable_sum _ fun x _ => (measurable i x).const_mul _).sub
    (Finset.measurable_sum _ fun x _ => (measurable i x).const_mul _)

end Lattice

/-! ## The sharp trace for the project's smooth approximations -/

section Traces

theorem test_integrable (u : Test) : Integrable u (volume : Measure Space) :=
  u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport

/-- The signed weight u dx of a smooth test. -/
def testWeight (u : Test) : Weight Space := density volume u (test_integrable u)

theorem testWeight_eval (u : Test) {f : Space → ℝ} (hf : Continuous f) :
    (testWeight u).eval f = ∫ x, f x * u x := by
  rw [testWeight, density_eval (test_integrable u) u.continuous.measurable
    hf.aestronglyMeasurable
    ((u.continuous.mul hf).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right)]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

theorem testWeight_controlled {u : Test} {Q : Set Space} (hu : u ∈ regionTests Q) {A : ℝ}
    (h : ∀ (x : Space) (r : ℝ), 0 < r → (∫ y in Metric.ball x r, |u y|) ≤ A * r ^ 2) :
    Controlled (testWeight u) Q A 0 := by
  refine density_controlled (test_integrable u) u.continuous.measurable
    (Eventually.of_forall fun x hx => hu (subset_tsupport u hx)) fun x r _ hr => ?_
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (test_integrable u).integrableOn]
  exact ENNReal.ofReal_le_ofReal (h x r hr)

/-- A fixed smooth test has quadratic growth, with a constant depending on it. -/
theorem test_growth (u : Test) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Space) (r : ℝ), 0 < r →
    (∫ y in Metric.ball x r, |u y|) ≤ A * r ^ 2 := by
  obtain ⟨M, hM⟩ := u.hasCompactSupport.exists_bound_of_continuous u.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hi : 0 ≤ ∫ y, |u y| := integral_nonneg fun y => abs_nonneg _
  refine ⟨8 * M + ∫ y, |u y|, by positivity, fun x r hr => ?_⟩
  rcases le_total r 1 with h | h
  · have hv : (volume : Measure Space).real (Metric.ball x r) = (2 * r) ^ 3 := by
      rw [Measure.real, Real.volume_pi_ball x hr, ENNReal.toReal_ofReal (by positivity)]
      simp
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Space))
      (s := Metric.ball x r) (f := fun y => |u y|) (C := M) measure_ball_lt_top
      (fun y _ => by simpa using hM y)
    rw [hv] at h1
    refine (le_abs_self _).trans (h1.trans ?_)
    have h2 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le h (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0, mul_nonneg hi (sq_nonneg r)]
  · refine (setIntegral_le_integral (test_integrable u).abs
      (Eventually.of_forall fun y => abs_nonneg _)).trans ?_
    have h2 : 1 ≤ r ^ 2 := one_le_pow₀ h
    nlinarith [mul_le_mul_of_nonneg_left h2 hi, mul_nonneg hM0 (sq_nonneg r)]

/-- For tests the abstract energy is the double integral against Lebesgue measure. -/
theorem testWeight_energy {u : Test} {Q : Set Space} {C : ℝ} {K : Space × Space → ℝ}
    (hQ : IsCompact Q) (hC : 0 ≤ C) (ker : LimitKernel Q C K) (hu : u ∈ regionTests Q) :
    (testWeight u).energy K = ∫ p : Space × Space, u p.1 * u p.2 * K p := by
  obtain ⟨A, hA, h⟩ := test_growth u
  exact density_energy_on (fun x => measure_singleton x) (test_integrable u)
    u.continuous.measurable hQ hA hC ker
    (Eventually.of_forall fun x hx => hu (subset_tsupport u hx)) (testWeight_controlled hu h)

variable {S Q : Set Space} {f : Test} {K : Space × Space → ℝ} {C : ℝ}

/-- The approximations are eventually supported in Q and have uniform growth. -/
theorem approximates_controlled {U : Set Space} {g : ℕ → Test} (h : Approximates U S f g)
    (hQ : tsupport f ∩ S ⊆ interior Q) : ∃ A : ℝ, 0 ≤ A ∧
      (∀ᶠ n in atTop, g n ∈ regionTests Q) ∧
      ∀ (n : ℕ) (x : Space) (r : ℝ), 0 < r → (∫ y in Metric.ball x r, |g n y|) ≤ A * r ^ 2 := by
  obtain ⟨_, h2, _, ⟨A, h4⟩, _⟩ := h
  refine ⟨max A 0, le_max_right _ _, ?_, fun n x r hr => (h4 n x r hr).trans ?_⟩
  · filter_upwards [h2 (interior Q) isOpen_interior hQ] with n hn using hn.trans interior_subset
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)

/-- Energies of differences of two one-sided approximations tend to zero. The
two approximations may come from different sides. -/
theorem approximates_cross {U U' : Set Space} {g g' : ℕ → Test}
    (h : Approximates U S f g) (h' : Approximates U' S f g') (hQ : IsCompact Q)
    (hf : tsupport f ∩ S ⊆ interior Q) (hC : 0 ≤ C) (ker : LimitKernel Q C K) :
    (∀ᶠ p in (atTop ×ˢ atTop : Filter (ℕ × ℕ)), g p.1 - g' p.2 ∈ regionTests Q) ∧
    Tendsto (fun p : ℕ × ℕ => (testWeight (g p.1 - g' p.2)).energy K) (atTop ×ˢ atTop)
      (𝓝 0) := by
  obtain ⟨A, hA, h1, h2⟩ := approximates_controlled h hf
  obtain ⟨A', hA', h1', h2'⟩ := approximates_controlled h' hf
  have val (p : ℕ × ℕ) (x : Space) : (g p.1 - g' p.2) x = g p.1 x - g' p.2 x := rfl
  have inside : ∀ᶠ p in (atTop ×ˢ atTop : Filter (ℕ × ℕ)),
      g p.1 - g' p.2 ∈ regionTests Q := by
    filter_upwards [h1.prod_inl atTop, h1'.prod_inr atTop] with p h3 h4
    exact (tsupport_sub (g p.1) (g' p.2)).trans (union_subset h3 h4)
  refine ⟨inside, ?_⟩
  have growth (p : ℕ × ℕ) (x : Space) (r : ℝ) (hr : 0 < r) :
      (∫ y in Metric.ball x r, |(g p.1 - g' p.2) y|) ≤ (A + A') * r ^ 2 := by
    have i1 := (test_integrable (g p.1)).abs.integrableOn (s := Metric.ball x r)
    have i2 := (test_integrable (g' p.2)).abs.integrableOn (s := Metric.ball x r)
    calc
      _ ≤ ∫ y in Metric.ball x r, (|g p.1 y| + |g' p.2 y|) := by
        refine integral_mono (test_integrable _).abs.integrableOn (i1.add i2) fun y => ?_
        exact abs_sub _ _
      _ = (∫ y in Metric.ball x r, |g p.1 y|) + ∫ y in Metric.ball x r, |g' p.2 y| :=
        integral_add i1 i2
      _ ≤ (A + A') * r ^ 2 := by
        rw [add_mul]
        exact add_le_add (h2 p.1 x r hr) (h2' p.2 x r hr)
  have controlled : ∀ᶠ p in (atTop ×ˢ atTop : Filter (ℕ × ℕ)),
      Controlled (testWeight (g p.1 - g' p.2)) Q (A + A') 0 := by
    filter_upwards [inside] with p hp using testWeight_controlled hp (growth p)
  have h0 : (zero Space).energy K = 0 := by simp [zero, Weight.energy_positive]
  rw [← h0]
  refine (energy_tendsto hQ (add_nonneg hA hA') hC (ker.kernels _) controlled
    (controlled_zero Q _ 0) (fun ψ => ?_) ?_).2.2
  · have h3 : (zero Space).eval ψ = 0 := by simp [zero, Weight.eval_positive]
    have h4 := ((h.2.2.2.2 ψ ψ.continuous).comp tendsto_fst).sub
      ((h'.2.2.2.2 ψ ψ.continuous).comp (tendsto_snd (f := (atTop : Filter ℕ))))
    rw [sub_self] at h4
    rw [h3]
    refine h4.congr fun p => ?_
    have int (u : Test) : Integrable (fun x => ψ x * u x) (volume : Measure Space) :=
      (ψ.continuous.mul u.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
    rw [testWeight_eval _ ψ.continuous]
    simp only [val, mul_sub, Function.comp]
    exact (integral_sub (int _) (int _)).symm
  · filter_upwards [controlled] with p hp
    exact offdiag_measurable (hQ.prod hQ) (carrier_prod hp.carrier hp.carrier)
      hp.growth.offdiag ker.cont

/-- Genuine random fields are almost surely additive on each pair of tests. -/
theorem field_sub {P : State} (hP : FieldLaw P) (u v : Test) :
    ∀ᵐ X ∂(P : Measure Field), X (u - v) = X u - X v := by
  obtain ⟨ν, rfl⟩ := hP
  have hm : MeasurableSet {X : Field | X (u - v) = X u - X v} :=
    measurableSet_eq_fun (measurable_pi_apply (u - v))
      ((measurable_pi_apply u).sub (measurable_pi_apply v))
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_subtypeVal.aemeasurable hm]
  refine Eventually.of_forall fun X => ?_
  have h1 := X.2.1 u ((-1 : ℝ) • v)
  rw [X.2.2.1, neg_smul, one_smul, ← sub_eq_add_neg] at h1
  rw [h1]
  ring

/-- Construction of one coordinate of the sharp trace. All one-sided smooth
approximations of the same surface test converge in L² and in probability
to one random variable, whichever side they come from. The conclusion has the form
needed in `SharpTrace`. The energy estimate `second` for the field and the
kernel conditions on the compact set Q are explicit hypotheses. -/
theorem trace_exists {P : State} (hP : FieldLaw P) (hQ : IsCompact Q)
    (hf : tsupport f ∩ S ⊆ interior Q) (hC : 0 ≤ C) (ker : LimitKernel Q C K)
    {B : ℝ}
    (second : ∀ u ∈ regionTests Q, meanSquare (P : Measure Field) (fun X => X u) ≤
      ENNReal.ofReal (B * ∫ p : Space × Space, u p.1 * u p.2 * K p)) :
    ∃ Y : Field → ℝ, MemLp Y 2 (P : Measure Field) ∧
      ∀ (U : Set Space) (g : ℕ → Test), Approximates U S f g →
        Tendsto (fun n => eLpNorm ((fun X : Field => X (g n)) - Y) 2 (P : Measure Field))
          atTop (𝓝 0) ∧
        TendstoInMeasure (P : Measure Field) (fun n X => X (g n)) atTop Y := by
  have meas (u : Test) : AEStronglyMeasurable (fun X : Field => X u) (P : Measure Field) :=
    (measurable_pi_apply u).aestronglyMeasurable
  have cross {U U' : Set Space} {g g' : ℕ → Test} (h : Approximates U S f g)
      (h' : Approximates U' S f g') :
      Tendsto (fun p : ℕ × ℕ => meanSquare (P : Measure Field)
        (fun X => X (g p.1) - X (g' p.2))) (atTop ×ˢ atTop) (𝓝 0) := by
    obtain ⟨h1, h2⟩ := approximates_cross h h' hQ hf hC ker
    have h3 := ENNReal.tendsto_ofReal (h2.const_mul B)
    rw [mul_zero, ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h1] with p hp
    rw [testWeight_energy hQ hC ker hp]
    refine le_trans (le_of_eq ?_) (second _ hp)
    refine lintegral_congr_ae ?_
    filter_upwards [field_sub hP (g p.1) (g' p.2)] with X hX
    rw [hX]
  by_cases hex : ∃ (U : Set Space) (g : ℕ → Test), Approximates U S f g
  · obtain ⟨U₀, g₀, h₀⟩ := hex
    obtain ⟨A, _, hin, _⟩ := approximates_controlled h₀ hf
    have finite : ∀ᶠ n in atTop, MemLp (fun X : Field => X (g₀ n)) 2 (P : Measure Field) := by
      filter_upwards [hin] with n hn
      have h1 := second (g₀ n) hn
      rw [← eLpNorm_sq (meas _)] at h1
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
      by_contra hn
      rw [not_lt, top_le_iff] at hn
      rw [hn, ENNReal.top_pow two_ne_zero, top_le_iff] at h1
      exact ENNReal.ofReal_ne_top h1
    obtain ⟨Y, hY, hlim⟩ := l2_complete_eventually finite (cross h₀ h₀)
    refine ⟨Y, hY, fun U g h => ?_⟩
    have h1 : Tendsto (fun n => eLpNorm ((fun X : Field => X (g n)) - Y) 2 (P : Measure Field))
        atTop (𝓝 0) :=
      l2_same_limit (fun n => meas (g₀ n)) (fun n => meas (g n)) hlim (cross h h₀)
    exact ⟨h1, tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1⟩
  · exact ⟨0, MemLp.zero, fun U g h => absurd ⟨U, g, h⟩ hex⟩

/-! ### Energies against surface area -/

theorem surface_integrable (f : Test) {A : ℝ} (hS : Growth (surfaceMeasure S) A 0) :
    Integrable f (surfaceMeasure S) := by
  have := hS.locallyFinite
  exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- The signed weight f dσ on the surface. -/
def surfaceWeight (S : Set Space) (f : Test) (hf : Integrable f (surfaceMeasure S)) :
    Weight Space := density (surfaceMeasure S) f hf

theorem surface_support (hf : tsupport f ∩ S ⊆ interior Q) (hQ : IsCompact Q) :
    ∀ᵐ x ∂surfaceMeasure S, f x ≠ 0 → x ∈ Q := by
  have hm : MeasurableSet ({x : Space | f x ≠ 0} \ Q) :=
    (isOpen_ne_fun f.continuous continuous_const).measurableSet.diff hQ.measurableSet
  rw [ae_iff]
  have he : {x : Space | ¬ (f x ≠ 0 → x ∈ Q)} = {x : Space | f x ≠ 0} \ Q := by
    ext x
    simp
  rw [he, surfaceMeasure, Measure.restrict_apply hm]
  have h0 : ({x : Space | f x ≠ 0} \ Q) ∩ S = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => hx.1.2 ?_
    exact interior_subset (hf ⟨subset_tsupport f hx.1.1, hx.2⟩)
  rw [h0, measure_empty]

/-- The energies of one-sided approximations converge to the surface energy.
Quadratic growth of surface area is the only additional geometric input. -/
theorem approximates_energy {U : Set Space} {g : ℕ → Test} (h : Approximates U S f g)
    (hQ : IsCompact Q) (hf : tsupport f ∩ S ⊆ interior Q) (hC : 0 ≤ C)
    (ker : LimitKernel Q C K) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (area : Growth (surfaceMeasure S) A₀ 0) :
    Tendsto (fun n => ∫ p : Space × Space, g n p.1 * g n p.2 * K p) atTop
      (𝓝 (∫ p, f p.1 * f p.2 * K p ∂(surfaceMeasure S).prod (surfaceMeasure S))) := by
  obtain ⟨A, hA, h1, h2⟩ := approximates_controlled h hf
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have fi := surface_integrable f area
  have := area.locallyFinite
  have supp := surface_support (S := S) hf hQ
  have hs : Controlled (surfaceWeight S f fi) Q (M * A₀) 0 := by
    refine density_controlled fi f.continuous.measurable supp fun x r h3 h4 => ?_
    calc
      ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂surfaceMeasure S ≤
          ∫⁻ _ in Metric.ball x r, ENNReal.ofReal M ∂surfaceMeasure S := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM y)
      _ = ENNReal.ofReal M * surfaceMeasure S (Metric.ball x r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (A₀ * r ^ 2) := by
        gcongr
        exact area x r h3 h4
      _ = ENNReal.ofReal (M * A₀ * r ^ 2) := by rw [← ENNReal.ofReal_mul hM0, mul_assoc]
  have hA' : 0 ≤ A + M * A₀ := by positivity
  have controlled : ∀ᶠ n in atTop, Controlled (testWeight (g n)) Q (A + M * A₀) 0 := by
    filter_upwards [h1] with n hn
    have h3 := testWeight_controlled hn (h2 n)
    exact ⟨h3.carrier, h3.growth.mono (le_add_of_nonneg_right (by positivity)) le_rfl⟩
  have hs' : Controlled (surfaceWeight S f fi) Q (A + M * A₀) 0 :=
    ⟨hs.carrier, hs.growth.mono (le_add_of_nonneg_left hA) le_rfl⟩
  have main := (energy_tendsto hQ hA' hC (ker.kernels atTop) controlled hs' (fun ψ => ?_)
    ?_).2.2
  · have h3 : (surfaceWeight S f fi).energy K =
        ∫ p, f p.1 * f p.2 * K p ∂(surfaceMeasure S).prod (surfaceMeasure S) :=
      density_energy_on area.singleton fi f.continuous.measurable hQ hA' hC ker supp hs'
    rw [← h3]
    refine main.congr' ?_
    filter_upwards [h1] with n hn using testWeight_energy hQ hC ker hn
  · have hi : Integrable (fun x => f x * ψ x) (surfaceMeasure S) :=
      (f.continuous.mul ψ.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
    rw [surfaceWeight, density_eval fi f.continuous.measurable
      ψ.continuous.aestronglyMeasurable hi]
    simp only [testWeight_eval _ ψ.continuous, mul_comm (f _)]
    exact h.2.2.2.2 ψ ψ.continuous
  · filter_upwards [controlled] with n hn
    exact offdiag_measurable (hQ.prod hQ) (carrier_prod hn.carrier hn.carrier)
      hn.growth.offdiag ker.cont

/-- The L² bound for the trace of the surface test f, with all constants
displayed. Here r exceeds the diameter of Q. -/
theorem trace_bound {P : State} {U : Set Space} {g : ℕ → Test} (h : Approximates U S f g)
    (hQ : IsCompact Q) (hf : tsupport f ∩ S ⊆ interior Q) (hC : 0 ≤ C)
    (ker : LimitKernel Q C K) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (area : Growth (surfaceMeasure S) A₀ 0)
    {r : ℝ} (hr : 0 < r) (diam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y < r) {B : ℝ} (hB : 0 ≤ B)
    (second : ∀ u ∈ regionTests Q, meanSquare (P : Measure Field) (fun X => X u) ≤
      ENNReal.ofReal (B * ∫ p : Space × Space, u p.1 * u p.2 * K p))
    {Y : Field → ℝ} (hY : AEStronglyMeasurable Y (P : Measure Field))
    (lim : Tendsto (fun n => eLpNorm ((fun X : Field => X (g n)) - Y) 2 (P : Measure Field))
      atTop (𝓝 0)) :
    meanSquare (P : Measure Field) Y ≤
      ENNReal.ofReal (B * (8 * C * A₀ * r * ∫ x, f x ^ 2 ∂surfaceMeasure S)) := by
  have := area.locallyFinite
  let σ := surfaceMeasure S
  let E := ∫ p, f p.1 * f p.2 * K p ∂σ.prod σ
  have supp := surface_support (S := S) hf hQ
  have hE : E ≤ 8 * C * A₀ * r * ∫ x, f x ^ 2 ∂σ := by
    have h2 : Integrable (fun x => f x ^ 2) σ :=
      (f.continuous.pow 2).integrable_of_hasCompactSupport (by
        simpa only [pow_two] using f.hasCompactSupport.mul_right (f' := f))
    have h3 := form_bound (τ := σ.restrict Q) hQ (ae_restrict_mem hQ.measurableSet) hA₀ hC hr
      (area.of_le Measure.restrict_le_self) ker diam f.continuous.measurable h2.restrict
    have h4 : ∫ p, f p.1 * f p.2 * K p ∂(σ.restrict Q).prod (σ.restrict Q) = E := by
      rw [Measure.prod_restrict]
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae supp,
        Measure.quasiMeasurePreserving_snd.ae supp] with p h5 h6 h7
      have : f p.1 * f p.2 = 0 := by
        by_contra hne
        exact h7 ⟨h5 (left_ne_zero_of_mul hne), h6 (right_ne_zero_of_mul hne)⟩
      rw [this, zero_mul]
    rw [h4] at h3
    refine (le_abs_self _).trans (h3.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral h2
      (Eventually.of_forall fun x => sq_nonneg _)) (by positivity)
  obtain ⟨_, _, h1, _⟩ := approximates_controlled h hf
  let q : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (B * ∫ p : Space × Space, g n p.1 * g n p.2 * K p) ^ (1 / 2 : ℝ)
  have hq : Tendsto (fun n => eLpNorm ((fun X : Field => X (g n)) - Y) 2 (P : Measure Field) +
      q n) atTop (𝓝 (0 + ENNReal.ofReal (B * E) ^ (1 / 2 : ℝ))) := by
    refine lim.add ?_
    exact (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal
      ((approximates_energy h hQ hf hC ker hA₀ area).const_mul B))
  have root (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hle : eLpNorm Y 2 (P : Measure Field) ≤ 0 + ENNReal.ofReal (B * E) ^ (1 / 2 : ℝ) := by
    refine ge_of_tendsto hq ?_
    filter_upwards [h1] with n hn
    have hm : AEStronglyMeasurable (fun X : Field => X (g n)) (P : Measure Field) :=
      (measurable_pi_apply (g n)).aestronglyMeasurable
    have h2 := second (g n) hn
    rw [← eLpNorm_sq hm] at h2
    have h3 : eLpNorm (fun X : Field => X (g n)) 2 (P : Measure Field) ≤ q n := by
      by_contra hlt
      have h4 := ENNReal.pow_lt_pow_left two_ne_zero (not_le.mp hlt)
      rw [root] at h4
      exact absurd h2 (not_le.mpr h4)
    have h5 : Y = (fun X : Field => X (g n)) - ((fun X : Field => X (g n)) - Y) := by abel
    calc
      eLpNorm Y 2 (P : Measure Field) = eLpNorm ((fun X : Field => X (g n)) -
          ((fun X : Field => X (g n)) - Y)) 2 (P : Measure Field) := by rw [← h5]
      _ ≤ _ := eLpNorm_sub_le one_le_two
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl h3
  rw [zero_add] at hle
  rw [← eLpNorm_sq hY]
  calc
    _ ≤ (ENNReal.ofReal (B * E) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (B * E) := root _
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE hB)

end Traces

end QuarticField.SharpEnergy
end
