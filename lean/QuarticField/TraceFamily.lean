-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CommonTrace
public import QuarticField.SharpEnergy
public import QuarticField.SurfaceTests
public import QuarticField.TiltIdentity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace CommonTrace
open SharpEnergy
variable {D : Set Space} {s : ℕ} {P : State} {γ : TraceMap}

/-- Within one enclosing open chart, a point of the exterior
cannot enter the closed domain through a different translate. -/
theorem period_free {z : Space} (h : closure D ⊆ Metric.ball z ((side s:ℝ)/2)) :
    Metric.ball z ((side s:ℝ)/2) ∩ exterior D ⊆ periodicExterior s D := by
  intro x hx k hk
  let y : Space := fun i => x i + (side s:ℝ) * k i
  have hy : y ∈ Metric.ball z ((side s:ℝ)/2) := h hk
  have hl : 0 < (side s:ℝ) := by unfold side; positivity
  have ht : ‖y-x‖ < (side s:ℝ) := by
    rw [← dist_eq_norm]
    have h1 := Metric.mem_ball.mp hx.1
    have h2 := Metric.mem_ball.mp hy
    linarith only [dist_triangle_right y x z,h1,h2]
  rw [pi_norm_lt_iff hl] at ht
  have hzero (i) : k i = 0 := by
    have hi := ht i
    rw [Pi.sub_apply,Real.norm_eq_abs] at hi
    change |x i + (side s:ℝ) * k i - x i| < _ at hi
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hl,mul_lt_iff_lt_one_right hl] at hi
    have h' : |k i| < 1 := by exact_mod_cast hi
    rw [abs_lt] at h'
    omega
  have he : y = x := by ext; simp [y,hzero]
  exact hx.2 (he ▸ (show y ∈ closure D from hk))

theorem read_periodic {family : Set State} (h : SharpTrace D family γ) (hp : P ∈ family)
    (hs : Encloses D s) : ReadFrom P (periodicExterior s D) γ := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨f,_,hf⟩ := h.2.2
  apply readFrom_of_tests
  intro i
  obtain ⟨⟨g,hg⟩,hlim⟩ := hf i (exterior D) (Or.inr rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.2.1 _ Metric.isOpen_ball
    (inter_subset_right.trans (frontier_subset_closure.trans hz)))
  refine ⟨fun n => g (n+N),fun n => ?_,(hlim g hg P hp).comp (tendsto_add_atTop_nat N)⟩
  exact (subset_inter (hN (n+N) (by omega)) (hg.1 _)).trans (period_free hz)

def family (p : Parameters) (D : Domain) (s₀ : ℕ) :=
  referenceFamily p D s₀ ∪ {P | BoxLimit p P} ∪ {P | LocallyNormal p P}

/-- A local continuum quadratic estimate at zero field. -/
def Energy (Q : State) (K : Set Space) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∃ G : Space × Space → ℝ, LimitKernel K C G ∧
    ∀ u ∈ regionTests K, meanSquare Q.toMeasure (fun X => X u) ≤
      ENNReal.ofReal (B * ∫ z : Space × Space, u z.1 * u z.2 * G z)

/-- Start with a zero-field energy bound on one chart. Transfer by the
exact constant-field tilt and local comparison. All reference laws and
all locally normal laws then use the same trace. -/
theorem from_energy {p : Parameters} (D : Domain) (s₀ : ℕ)
    (hd : UniformDensities p) (he : ∃ P, BoxLimit p P)
    {Q T : State} (hs : Encloses D.val s) (ht : Reference p s T)
    (hq : FieldLaw Q) (hac : T.toMeasure ≪ Q.toMeasure)
    {K : Set Space} (hk : IsCompact K) (hsu : frontier D.val ⊆ interior K)
    (hen : Energy Q K)
    (ha : ∀ f U, U = D.val ∨ U = exterior D.val →
      ∃ g : ℕ → Test, Approximates U (frontier D.val) f g) :
    ∃ γ : TraceMap, SharpTrace D.val (family p D s₀) γ ∧
      ∀ t ≥ s₀, Encloses D.val t → ∀ P, Reference p t P →
        ReadFrom P (periodicExterior t D.val) γ := by
  obtain ⟨C,B,hc,_,G,hG,hqf⟩ := hen
  obtain ⟨f,hf⟩ := Tests.dense (frontier D.val)
  choose Y hY hlim using fun i => trace_exists (f := f i) hq hk
    (inter_subset_right.trans hsu) hc hG hqf
  have near (P) (hp : P ∈ family p D s₀) :
      ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧ marginal P W ≪ marginal Q W := by
    obtain ⟨W,ho,hW,hp'⟩ := near_reference hd he hs ht hp
    exact ⟨W,ho,hW,hp'.trans (hac.map (measurable_observe W))⟩
  obtain ⟨γ,sharp,_⟩ := exists_common_trace (Y := Y) hf (fun i => ha (f i))
    (fun i U _ g hg => (hlim i U g hg).2) near
  have h := sharpTrace_mono (subset_insert _ _) sharp
  exact ⟨γ,h,fun t h₀ hD P hP =>
    read_periodic h (Or.inl (Or.inl ⟨t,h₀,hD,hP⟩)) hD⟩

end CommonTrace

end QuarticField
end
