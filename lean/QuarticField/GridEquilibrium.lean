-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridTestData
public import QuarticField.LangevinPrediction
public import QuarticField.GridScale
public import QuarticField.MeshNoise

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped RealInnerProductSpace
open Surface LocalizePredictor NormalProjection GridSurface PinGradient Denoise
namespace GridEquilibrium
open GridCutBounds GridDynamics
open FibreVariance (weights)

variable {D : Set Space} {hD : BoundedDomain D} {s n R l : ℕ}
  {p : Parameters} {c L U A b η c₀ T K k : ℝ}
  {N : SurfaceNet (frontier D) (η/(20*k)) c₀}

variable (data : AtMesh p hD s n R c L U A b η c₀ T k N)
  (σ : Fin l ≃ Fixed (masses (frontier D) s n))
  {f : (Fixed (masses (frontier D) s n) → ℝ) → ℝ}

def noiseLevel {S : Set Space} {s n l q : ℕ} (σ : Fin l ≃ Fixed (masses S s n))
    (b : Fin q → Fixed (masses S s n) → ℝ) (y : Vec l) :=
  ProjectedNoise.X (weights σ) (FibreVariance.rows σ b) y

include data

theorem prediction (src : Inputs.FibreEquilibrium) (spin : Inputs.SpinInequalities)
    (ha : 0 < a c₀ η) (hd : 0 < d b η) (M : ℕ)
    (mass : ∑ i, masses (frontier D) s n i = (surfaceMeasure (frontier D)).real univ)
    (hf : CoordLip f (FixedPinsResponse.pinCost (cube n R) (masses (frontier D) s n) M))
    (hb : ∀ x, |f x| ≤ 1) :
    let m := masses (frontier D) s n
    let gain := d b η * a c₀ η / 8
    let g := GridTestData.g σ R M
    let J : Torus n s → Torus n s → ℝ := interaction n adj
    let h := fun _ : Torus n s => mesh n ^ 3 * p.field
    let μ := (LatticeGibbs.Quartic.gibbsMeasure J h (fun _ => diagonal p n)
      (fun _ => p.coupling * mesh n ^ 3)).prod (standard l)
    let w := NoisyResponse.pinWeight σ (zero_lt_one.trans_le data.one_le_k) (masses_nonneg _ _ _)
    let Z := fun x => noiseLevel σ (NetCover.bump (frontier_compact hD) N s n)
      (Posterior.observation w (NoisyResponse.readPins σ) x)
    ∃ q : E N.d → ℝ, Estimates (ι (weights σ) (patchRows hD N σ)) (cutoff hD N R σ)
      q k 1 (ordinaryFactor gain g) (distantFactor gain (Real.sqrt (2*T)) T g) ∧
      ProjectionLoss.Tested μ (fun x => NoisyResponse.onLayer m f x.1) Z q := by
  intro m gain g J h μ w Z
  have hm : ∀ i, 0 ≤ m i := masses_nonneg _ _ _
  have hr := row_data data spin
  obtain ⟨test,_,iso,_⟩ := GridTestData.grid_test_data data σ spin (Nat.cast_nonneg M) mass hf hb
  have hs (x : E l) (i : Torus n s) (hi : m i ≠ 0) :
      readPins σ (score p k σ h x) i =
        DirectionBound.drift J h (fun _ => diagonal p n)
          (p.coupling * mesh n^3) m k (readPins σ x) i :=
    PinCoordinates.full_z σ hm _ ⟨i,hi⟩
  have hf' : Measurable (NoisyResponse.onLayer m f) :=
    hf.continuous.measurable.comp (Split.right_measurable (fun i => m i = 0))
  obtain ⟨q,hq,ht⟩ := PinCoordinates.coupled_prediction σ hm src (realizes p k σ h) hr hs
    (patch_fibre data σ ha hd) iso (adjoint_ι _ _) rfl (cutoff_commutes data σ)
    (cutoff_action hD N R σ) data.moment_nonneg (mask_moment data) hf' (fun _ => hb _) test
  refine ⟨q,hq,?_⟩
  have eq : Z = fun x => π (weights σ) (patchRows hD N σ)
      ((WeightedCoordinates.U (weights σ) (FibreVariance.pos σ hm)).symm
        (Posterior.observation w (NoisyResponse.readPins σ) x)) := by
    funext x
    exact (ProjectedNoise.π_fromCoords (FibreVariance.pos σ hm) (patchRows hD N σ)
      (Posterior.observation w (NoisyResponse.readPins σ) x)).symm
  rw [eq]
  exact ht

end GridEquilibrium

end QuarticField
end
