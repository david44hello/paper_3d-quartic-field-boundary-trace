-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicInverse
public import QuarticField.TraceTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open SharpEnergy
variable {s : ℕ} {p : Parameters} {K : Set Space}

/-- Periodic lattice kernels, their limit away from coincidences,
and sampling of smooth functions in one compact chart. These are the
remaining free-field and quadrature hypotheses here. -/
structure Sampling (s : ℕ) (K : Set Space) where
  sites : ℕ → Set Space
  z : ∀ n, Torus n s → Space
  G : ℕ → Space × Space → ℝ
  limit : Space × Space → ℝ
  sizeBound : ℝ
  positive : 0 ≤ sizeBound
  kernel : Kernels atTop K sites mesh sizeBound G limit
  agrees : ∀ᶠ n in atTop, ∀ i j, G n (z n i,z n j) = freePair n s i j
  weights : Test → ∀ n, Torus n s → ℝ
  evaluates : ∀ f ∈ regionTests K, ∀ᶠ n in atTop, ∀ φ,
    torusField n s φ f = smear (weights f n) φ
  control : ∀ f ∈ regionTests K, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
    Controlled (atoms (z n) (weights f n)) (sites n) A (mesh n)
  weak : ∀ f ∈ regionTests K, ∀ g : C(Space, ℝ),
    Tendsto (fun n => (atoms (z n) (weights f n)).eval g) atTop (𝓝 ((testWeight f).eval g))

theorem Sampling.smooth (data : Sampling s K) (hk : IsCompact K) {f : Test}
    (hf : f ∈ regionTests K) :
    Tendsto (fun n => ∑ i, ∑ j, data.weights f n i * freePair n s i j * data.weights f n j)
      atTop (𝓝 (∫ u : Space × Space, f u.1 * f u.2 * data.limit u)) := by
  obtain ⟨A,hA,ha⟩ := data.control f hf
  obtain ⟨B,hB,hb⟩ := test_growth f
  have h1 : ∀ᶠ n in atTop, Controlled (atoms (data.z n) (data.weights f n)) (data.sites n)
      (max A B) (mesh n) := ha.mono fun _ h =>
    ⟨h.carrier,h.growth.mono (le_max_left _ _) le_rfl⟩
  have h2 : Controlled (testWeight f) K (max A B) 0 :=
    ⟨(testWeight_controlled hf hb).carrier,
      (testWeight_controlled hf hb).growth.mono (le_max_right _ _) le_rfl⟩
  have h3 (n) : Integrable (data.G n)
      ((atoms (data.z n) (data.weights f n)).total.prod (atoms (data.z n) (data.weights f n)).total) := by
    have hi := atoms_integrable (data.z n) (data.weights f n) 0 (data.G n)
    have he : (atoms (data.z n) 0).total = 0 := by simp [atoms_total]
    rwa [he,add_zero] at hi
  have ht := (energy_tendsto hk (le_max_of_le_left hA) data.positive data.kernel h1 h2
    (data.weak f hf) (Eventually.of_forall fun n => (h3 n).aestronglyMeasurable)).2.2
  rw [testWeight_energy hk data.positive data.kernel.limit hf] at ht
  refine ht.congr' ?_
  filter_upwards [data.agrees] with n hn
  simp only [atoms_energy,hn]

def coordinate (f : Test) (P : State) : ProbabilityMeasure ℝ :=
  P.map (fun X => X f)

theorem coordinate_weak {P : ℕ → State} {Q : State} (h : LocalWeak P Q) (f : Test) :
    Tendsto (fun n => coordinate f (P n)) atTop (𝓝 (coordinate f Q)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hm : Measurable (fun X : Field => X f) := measurable_pi_apply _
  have he (T : State) : (∫ x, g x ∂(coordinate f T).toMeasure) =
      ∫ X, g (X f) ∂T.toMeasure := by
    rw [coordinate, ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable
      g.continuous.measurable.aestronglyMeasurable]
  simp_rw [he]
  refine h.2.2 _ ⟨g.continuous.measurable.comp hm,⟨‖g‖,?_⟩,?_⟩
  · intro X
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (X f)
  · intro X Y hx hy hxy
    exact (g.continuous.tendsto _).comp (hxy.test hx hy f)

theorem coord_sq (P : State) (f : Test) :
    meanSquare (coordinate f P).toMeasure id = meanSquare P.toMeasure (fun X => X f) := by
  rw [coordinate,ProbabilityMeasure.toMeasure_map,meanSquare,
    lintegral_map (by fun_prop) (measurable_pi_apply f)]
  rfl

theorem smooth_energy (data : Sampling s K) (hk : IsCompact K)
    (dom : Inputs.GaussianDomination p) (spin : Inputs.PairInequalities)
    (bump : Inputs.ChartMoments p) {Q : State}
    (hq : Reference (FieldTilt.zero p) s Q) : CommonTrace.Energy Q K := by
  obtain ⟨B,hB,hb⟩ := trace_energy dom spin bump s
  refine ⟨data.sizeBound,B,data.positive,hB.le,data.limit,data.kernel.limit,fun f hf => ?_⟩
  rw [← coord_sq]
  refine second_moment_limit (coordinate_weak hq.2 f) ((data.smooth hk hf).const_mul B) ?_
  filter_upwards [hb,data.evaluates f hf] with n hn he
  rw [coord_sq,torusState, ProbabilityMeasure.toMeasure_map,meanSquare,
    lintegral_map (by fun_prop) (measurable_torusField _ _)]
  simp_rw [he]
  exact hn (data.weights f n)

end Infrared

end QuarticField
end
