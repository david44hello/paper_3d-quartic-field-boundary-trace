-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.NoisyRisk
public import QuarticField.RiskReduction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Denoise PinGradient NoisyResponse SoftHessian Surface LatticeGibbs.Quartic
namespace FibreVariance

variable {n s q : ℕ} {m ρ : Torus n s → ℝ} {c B U C k a d A : ℝ}
  {b : Fin q → Fixed m → ℝ} {p : Parameters} {G : (Free m → ℝ) → ℝ}

def sums (b : Fin q → Fixed m → ℝ) (y : Fixed m → ℝ) (i : Fin q) :=
  ∑ j : Fixed m, m j.val * b i j * y j

theorem sums_meas (b : Fin q → Fixed m → ℝ) : Measurable (sums b) := by
  unfold sums
  fun_prop

theorem pin_agreement (hg : Measurable G) (hb : ∀ x, |G x| ≤ 1)
    {F : (Torus n s → ℝ) → ℝ}
    (he : ∀ φ, F φ = G (Split.left (fun i => m i = 0) φ))
    {Z : (Torus n s → ℝ) → Vec q}
    (hz : ∀ φ, Z φ = sums b (Split.right (fun i => m i = 0) φ)) :
    Posterior.Agrees (periodic p n s).toMeasure Z
      (onLayer m (layerMean p m (fun _ => mesh n ^ 3 * p.field) G)) F := by
  rintro g hgm ⟨M,hM⟩
  have hi := periodic_conditional p hg hb (hgm.comp (sums_meas b))
    (fun y => hM (sums b y))
  simp_rw [he,hz]
  exact hi.symm

theorem read_sums {l : ℕ} (σ : Fin l ≃ Fixed m) (b : Fin q → Fixed m → ℝ)
    (φ : Torus n s → ℝ) :
    Posterior.project (weights σ) (rows σ b) (readPins σ φ) =
      sums b (Split.right (fun i => m i = 0) φ) := by
  funext i
  unfold sums
  rw [← σ.sum_comp]
  rfl

/-- The prediction on all pins of a periodic field. All data and
estimates here are finite-dimensional at the specified mesh. -/
theorem torus_risk (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities) (p : Parameters)
    (geom : Layer m ρ c B) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (collar : ∀ u, (∑ x, Surface.weight ρ x * dirichlet p m x u) ≤ U * ρ u)
    (hk : 0 < k) (ha : 0 < a) (hd : 0 < d) (hA : A ≤ Real.sqrt k)
    (hr : ∀ i, m i ≠ 0 → row m (torusPair p m k) i ≤ 1/k + A * Real.sqrt k / k^2)
    (large : (8*A / (d*a))^2 ≤ k)
    (cover : Cover m (torusPair p m k) k a d b)
    (disj : ∀ i j, i ≠ j → ∀ x, b i x * b j x = 0)
    (hG : Measurable G) (hb : ∀ x, |G x| ≤ 1)
    (lipG : CoordLip G (fun _ => C * mesh n ^ 3))
    {F : (Torus n s → ℝ) → ℝ} (hf : Measurable F)
    (he : ∀ φ, F φ = G (Split.left (fun i => m i = 0) φ))
    {Z : (Torus n s → ℝ) → Vec q} (hz : Measurable Z)
    (hZ : ∀ φ, Z φ = sums b (Split.right (fun i => m i = 0) φ))
    (w : Weight q) (hw : ∀ i, w.val i = k / ∑ j : Fixed m, m j.val * (b i j)^2) :
    let f := onLayer m (layerMean p m (fun _ => mesh n ^ 3 * p.field) G)
    let M := 24 * C * U / c
    (∫ φ, (f φ - predictor 1 (Posterior.parameters (periodic p n s) F Z w) (Z φ))^2
        ∂(periodic p n s).toMeasure) ≤
      2 * square m (fun _ => M) / k + square m (fun _ => 2*M) / (d*a*k/8) := by
  intro f M
  have hl := mul_pos p.positive (pow_pos (mesh_pos n) 3)
  let h := fun _ : Torus n s => mesh n ^ 3 * p.field
  have hμ : (periodic p n s).toMeasure = gibbsMeasure (interaction n adj) h
      (fun _ => diagonal p n) (fun _ => p.coupling * mesh n^3) := by
    simp only [periodic, QuarticField.law, coe_gibbsLaw, add_zero, h]
  have hm := torus_bounds k spin p h geom hU hC collar hk hA hr hb lipG
  have hmf : Measurable f :=
    (layer_measurable p h hG).comp (Split.right_measurable (fun i => m i = 0))
  have hbf (φ) : |f φ| ≤ 1 := layer_bounded p h hb _
  have hbu (φ) : |F φ| ≤ 1 := by rw [he]; exact hb _
  let σ := (Fintype.equivFin (Fixed m)).symm
  have proj (φ) : Posterior.project (weights σ) (rows σ b) (readPins σ φ) = Z φ :=
    (read_sums σ b φ).trans (hZ φ).symm
  have hM : 0 ≤ M := div_nonneg (by positivity) geom.pos.le
  exact risk σ bl spin hl (Cut.bonds_symm _) (Cut.bonds_nonneg _) hk geom.nonneg ha hd hM
    hr large cover hm hmf hbf disj hμ hf hbu hz proj w hw (pin_agreement hG hb he hZ)

end FibreVariance

end QuarticField
end
