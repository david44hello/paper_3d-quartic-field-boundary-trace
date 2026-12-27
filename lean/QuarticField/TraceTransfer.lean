-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TraceFamily
public import QuarticField.SmoothSide
public import QuarticField.SideBalls
public import QuarticField.SurfaceGrowth
public import QuarticField.CompareLaws

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped NNReal

theorem uniform_densities {p : Parameters} (spin : Inputs.SpinInequalities)
    (h : Comparison.FixedDistance p) : UniformDensities p := by
  intro U ho hb s T hs ht
  obtain ⟨C,hC,hpair⟩ := Recenter.paired spin h hs
  let c : ℝ≥0 := ⟨C+1,by positivity⟩
  have hc : C ≤ (c:ℝ) := by change C ≤ C+1; linarith
  refine ⟨c,by change (0:ℝ) < C+1; positivity,?_⟩
  intro P hp
  obtain ⟨a,D,Q,ha,hq,hP⟩ := hp
  have hT := ht.2.subseq ha.1
  have hle (F : Inside U → ℝ) (hf : ∀ y, F y ∈ Icc 0 1) (R : State) :
      C * Recenter.E U F R ≤ (c:ℝ) * Recenter.E U F R :=
    mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => (hf _).1)
  constructor
  · apply DensityPass.marginal_le ho hb hP hT
    intro F hf hF ε he
    filter_upwards [hpair a D Q ha hq ε he] with j hj
    exact (hj F hf hF).1.trans (add_le_add (hle F hF _) le_rfl)
  · apply DensityPass.marginal_le ho hb hT hP
    intro F hf hF ε he
    filter_upwards [hpair a D Q ha hq ε he] with j hj
    exact (hj F hf hF).2.trans (add_le_add (hle F hF _) le_rfl)

namespace CommonTrace
open SharpEnergy

def AreaBound (S : Set Space) : Prop :=
  ∃ A, 0 ≤ A ∧ Growth (surfaceMeasure S) A 0

/-- Smooth approximations on both sides, built using a finite partition
and smooth bumps in balls supplied by regularity. -/
theorem both_sides {D : Set Space} (hd : Regular D) (hb : AreaBound (frontier D))
    (f : Test) (U : Set Space) (hu : U = D ∨ U = exterior D) :
    ∃ g : ℕ → Test, Approximates U (frontier D) f g := by
  obtain ⟨A,hA,hg⟩ := hb
  have hk : IsCompact (tsupport f ∩ frontier D) :=
    f.hasCompactSupport.isCompact.inter_right isClosed_frontier
  exact SmoothSide.approximates_exists isClosed_frontier hA hg
    (SideBalls.side_balls hd hk inter_subset_right hu)

theorem energy_transfer {p : Parameters} (D : Domain) (s₀ : ℕ)
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (he : ∃ P, BoxLimit p P) (hw : Inputs.ChartMoments p)
    {s : ℕ} (hs : Encloses D.val s)
    {Q : State} (hq : Reference (FieldTilt.zero p) s Q)
    {K : Set Space} (hk : IsCompact K) (hsu : frontier D.val ⊆ interior K)
    (hen : Energy Q K) :
    ∃ γ : TraceMap, SharpTrace D.val (family p D s₀) γ ∧
      ∀ t ≥ s₀, Encloses D.val t → ∀ P, Reference p t P →
        ReadFrom P (periodicExterior t D.val) γ := by
  obtain ⟨T,ht,hT⟩ := FieldTilt.at_field p hw (s := s) (Q := Q) hq.2
  have hac : T.toMeasure ≪ Q.toMeasure := by
    rw [ht]; exact tilted_absolutelyContinuous _ _
  exact from_energy D s₀ (uniform_densities spin fixed) he hs
    (T := T) ⟨hq.1,hT⟩ hq.2.1 hac hk hsu hen (both_sides D.property.1 (SurfaceGrowth.surface_growth D.property))

end CommonTrace

end QuarticField
end
