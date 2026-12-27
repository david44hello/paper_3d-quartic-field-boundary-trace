-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinEnvelope
public import QuarticField.PinInterval

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mesh
open Critical ProbabilityTheory
variable {p : Parameters} {K : Specification}

/-- Transfer any interval holding on a cofinal set of meshes. The trace
is observed in the same exterior chart on which the finite pin bound
is tested. Absolute continuity then gives the interval in every state. -/
theorem state_envelope (spin : Inputs.SpinInequalities) (common : CommonLaws p K)
    (density : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    {P : State} (hp : DLR p K P) {R : ℕ} (hR : 0 < R)
    (D : Domain) (hD : Metric.ball (0 : Space) (R : ℝ) ⊆ D.val)
    {g : Inside D.val → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {F : Field → ℝ} (hf : ContinuousObservable F)
    (hloc : Measurable[regionSigma (Metric.ball (0 : Space) (R : ℝ))] F)
    (eq : F = g ∘ observe D.val)
    (c δ : ℝ) (hδ : 0 ≤ δ)
    (hpin : ∃ᶠ n in atTop, ∀ η : Pins (cube n R), admissible n η →
      |expectation (pinnedField p n (cube n R) η) F - c| ≤ δ) :
    |expectation P F - c| ≤ δ := by
  subst F
  obtain ⟨N,href,hk⟩ := common
  obtain ⟨s,hs,hpow,hchart⟩ := large_chart D (N+8*R)
  have hs' : N ≤ s := by omega
  have hside : 8*R ≤ side s := by unfold side; omega
  obtain ⟨T,ht⟩ := (href s hs' hpow).exists
  have enc : Encloses D.val s := ⟨0,hchart⟩
  have ht' : T ∈ referenceFamily p D N := ⟨s,hs',enc,ht⟩
  have tr := (hk D).1
  have : IsMarkovKernel (K.inside D) := (hk D).2.2.1.1
  have hc := PinInterval.transfer spin hR hside hD ht hf hloc hδ hpin
  have hv := on_trace (CommonTrace.period_free hchart)
    (Metric.isOpen_ball.inter isClosed_closure.isOpen_compl) tr.1
    (chart_read tr (Or.inl (Or.inl ht')) hchart) ((hk D).2.1 s hs' enc T ht).2.1
    ht.2.1 hg hf hc
  have bound := state_interval hp tr.1 hg hM
    (hp.1.trace_ac density hex enc ht tr (Or.inr hp.1) (Or.inl (Or.inl ht'))) hv
  rw [abs_le]
  constructor <;> linarith only [bound.1,bound.2]

theorem pin_envelope (spin : Inputs.SpinInequalities) (common : CommonLaws p K)
    (density : UniformDensities p) (hex : ∃ Q, BoxLimit p Q) : PinEnvelope p K := by
  intro P hp F hf
  filter_upwards [eventually_gt_atTop 0,supported hf,cylinder_local hf] with R hR supp hloc
  obtain ⟨D,hD⟩ := domain_exists R
  obtain ⟨g,hg,⟨M,hM⟩,he⟩ := supp D hD
  exact state_envelope spin common density hex hp hR D hD hg hM hf.observable hloc he

theorem interior_approx (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : CompactBoxes p) : InteriorApprox p K :=
  (pin_envelope spin common (uniform_densities spin fixed) tight.exists_limit).approx

end Mesh

end QuarticField
end
