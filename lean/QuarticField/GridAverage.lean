-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridEquilibrium
public import QuarticField.MaskLift
public import QuarticField.NoiseAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Surface LocalizePredictor NormalProjection GridSurface PinGradient Denoise
namespace GridEquilibrium
open GridCutBounds GridDynamics
open FibreVariance (weights)
open CoupledDrift (imageFactor totalFactor firstFactor secondFactor)

variable {D : Domain} {s n R l : ℕ} {p : Parameters} {c L U A b η c₀ T K k : ℝ}
  {N : SurfaceNet (frontier D.val) (η/(20*k)) c₀}

def lipCost (M : ℕ) (area a d : ℝ) :=
  2 * ((M:ℝ) * Real.sqrt area) * totalFactor (d*a/8)

theorem rates {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hT : 0 ≤ T)
    (M : ℕ) (area : ℝ) (g : E l) (hg : ‖g‖ ≤ (M:ℝ) * Real.sqrt area) :
    ordinaryFactor (d*a/8) g ≤ lipCost M area a d ∧
    distantFactor (d*a/8) (Real.sqrt (2*T)) T g ^ 2 ≤ GridScale.imageCost M area a d T ^ 2 := by
  have ht : 0 ≤ totalFactor (d*a/8) := by unfold totalFactor; positivity
  have hi : 0 ≤ imageFactor (d*a/8) (Real.sqrt (2*T)) T := by
    unfold imageFactor secondFactor firstFactor totalFactor
    positivity
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) ht
  · exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hi)
      (mul_le_mul_of_nonneg_right hg hi) 2

theorem pin_lip {I : Type} [Fintype I] {m : I → ℝ} {f : (Fixed m → ℝ) → ℝ}
    {B : Fixed m → ℝ} {M : ℝ} (hf : CoordLip f B) (hB : ∀ i, B i ≤ M*m i.val) :
    CoordLip f (fun i => M*m i.val) := by
  intro x i t
  exact (hf x i t).trans (mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _))

theorem normalized (src : Inputs.FibreEquilibrium) (bl : Inputs.FibreBL)
    (spin : Inputs.SpinInequalities) (M : ℕ)
    (ha : 0 < a c₀ η) (hd : 0 < d b η) (hk : 0 < k) (hK : 0 ≤ K)
    (setup : GridScale.Ready p D.property s n c L U A b η c₀ T K k hk N)
    (small : GridScale.error M ((surfaceMeasure (frontier D.val)).real univ)
      (a c₀ η) (d b η) T K k ≤ 1/((M:ℝ)+1)) :
    MaskLift.NormalizedBound p D s R M n N.b (NetCutoff.retained R N)
      (MaskLift.variances (frontier_compact D.property) s n N.b)
      (lipCost M ((surfaceMeasure (frontier D.val)).real univ) (a c₀ η) (d b η)) := by
  unfold MaskLift.NormalizedBound
  intro m f hb hf
  let hS := frontier_compact D.property
  let σ := (Fintype.equivFin (Fixed m)).symm
  let q := GridScale.tests N.b
  let j : Fin N.d → ℕ := Fin.val
  let B := NetCover.bump hS N s n
  have hq (i : Fin N.d) : q (j i) = N.b i := GridScale.tests_val _ i
  let data := setup.geometry R
  let area := (surfaceMeasure (frontier D.val)).real univ
  have hm : ∀ i, 0 ≤ m i := masses_nonneg _ _ _
  have hlip : CoordLip f (fun i => (M:ℝ) * m i.val) := by
    apply pin_lip hf
    intro i
    unfold FixedPinsResponse.pinCost
    split
    · exact le_rfl
    exact mul_nonneg (Nat.cast_nonneg _) (hm _)
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h := fun _ : Torus n s => mesh n ^ 3 * p.field
  let r := fun _ : Torus n s => diagonal p n
  let quart := p.coupling * mesh n^3
  let μ := LatticeGibbs.Quartic.gibbsMeasure J h r (fun _ => quart)
  have hμ : (periodic p n s).toMeasure = μ := by
    simp only [periodic,QuarticField.law,LatticeGibbs.Quartic.coe_gibbsLaw,add_zero,μ,J,h,r,quart]
  have hl : 0 < quart := mul_pos p.positive (pow_pos (mesh_pos n) _)
  have est := NoisyResponse.layer_bounds J h r quart m k spin hl (Cut.bonds_symm _)
    (Cut.bonds_nonneg _) hk hm (Nat.cast_nonneg M) (fun i hi => (data.rows i hi).2) hb hlip
  have hv : Measurable (NoisyResponse.onLayer m f) :=
    hf.continuous.measurable.comp (Split.right_measurable (fun i => m i = 0))
  obtain ⟨pred,hpred,tested⟩ := prediction data σ src spin ha hd M setup.total hf hb
  have ret := GridTestData.retains data σ
  let α := noiseLevel σ B
  let t := MeshNoise.decode (MeshNoise.variances hS s n N.b)
  let X := MeshNoise.clean σ hS q j
  let noise := MeshNoise.noise σ hS q j hk
  let w := NoisyResponse.pinWeight σ hk hm
  have eq : ProjectedMoment.bumpRows σ hS q j = FibreVariance.rows σ B := by
    funext i x
    rw [ProjectedMoment.bumpRows,hq]
    rfl
  have mα : Measurable α := (ProjectedNoise.X_continuous _ _).measurable
  have decode (y) : Posterior.project (weights σ) (FibreVariance.rows σ B) y = t (α y) := by
    have hh := MeshNoise.decode_project σ hS N q j hq setup.projected y
    rw [eq] at hh
    exact hh.symm
  have he (x : (Torus n s → ℝ) × Vec (Fintype.card (Fixed m))) :
      X x.1 + noise x.2 = α (Posterior.observation w (NoisyResponse.readPins σ) x) := by
    have hh := MeshNoise.noisy_grid σ hS q j hk x
    rw [eq] at hh
    exact hh
  have hi := MeshNoise.moment σ hS N q j hq setup.projected
  dsimp only at hi
  rw [hμ] at hi
  obtain ⟨g,_,bg,lip,_,_,loss⟩ := NoiseAverage.exists_predictor σ bl spin data.one_le_k hl
    (Cut.bonds_symm _) (Cut.bonds_nonneg _) hm ha hd (Nat.cast_nonneg M)
    (fun i hx => (data.rows i hx).1) data.gain data.cover est hv (fun _ => hb _)
    w (fun _ => rfl) mα t.continuous.measurable decode hpred tested (ae_of_all _ he) ret
    (MeshNoise.clean_continuous σ hS q j).aestronglyMeasurable
    (MeshNoise.noise_continuous σ hS q j hk).aestronglyMeasurable hi.1 hi.2
  have bound := rates ha hd data.moment_nonneg M area (GridTestData.g σ R M)
    (GridTestData.norm_g σ R (Nat.cast_nonneg M) setup.total)
  refine ⟨g,bg,fun x y => (lip x y).trans
    (mul_le_mul_of_nonneg_right bound.1 (norm_nonneg _)),?_⟩
  have hmain : (∫ φ, (f (fun i => φ i.val) - g (X φ))^2 ∂μ) ≤ 1/((M:ℝ)+1) := by
    refine loss.trans (le_trans ?_ small)
    erw [setup.total]
    unfold GridScale.error
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound.2 (by norm_num)) hK))
      (by positivity)
  rw [hμ]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hmain
  refine ae_of_all _ fun φ => ?_
  change (_ - g _)^2 = (_ - g (MeshNoise.clean σ hS q j φ))^2
  rw [MeshNoise.clean_eq σ hS N q j hq]
  rfl

end GridEquilibrium

end QuarticField
end
