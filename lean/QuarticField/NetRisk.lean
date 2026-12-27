-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusRisk
public import QuarticField.NetCover
public import QuarticField.GridRows

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Denoise PinGradient NoisyResponse SoftHessian Surface
namespace NetRisk
open JointPredictor GridSurface FibreVariance

variable {S : Set Space} {s n : ℕ} {p : Parameters} {c B U C k a d A r c₀ : ℝ}
  {f : ℕ → Test} {D : Domain} {F : Field → ℝ}

theorem coordinates (N : SurfaceNet S r c₀) (hS : IsCompact S) (s n : ℕ)
    {j : Fin N.d → ℕ} (hj : ∀ i, f (j i) = N.b i) (φ : Torus n s → ℝ) :
    gridVector hS s f j n φ = sums (NetCover.bump hS N s n)
      (Split.right (fun i => masses S s n i = 0) φ) := by
  funext i
  unfold gridVector Infrared.smear
  rw [hj]
  exact sum_onPins (masses S s n) _ (fun x hx => by rw [smears,hx,zero_mul,zero_mul])

theorem precision (N : SurfaceNet S r c₀) (hS : IsCompact S) (s n : ℕ)
    {j : Fin N.d → ℕ} (hj : ∀ i, f (j i) = N.b i) (hk : 0 < k)
    (pos : ∀ i, 0 < ∑ x : Fixed (masses S s n),
      masses S s n x.val * (NetCover.bump hS N s n i x)^2) :
    ∀ i, (gridWeight hS s f j hk n).val i = k / ∑ x : Fixed (masses S s n),
      masses S s n x.val * (NetCover.bump hS N s n i x)^2 := by
  intro i
  have hv : 0 < gridVariance hS s (f (j i)) n := by
    rw [hj,gridVariance,← NetCover.sum_pow]
    exact pos i
  simp only [gridWeight,ite_eq_left hv]
  rw [gridVariance,hj,NetCover.sum_pow]

theorem positive_variance (N : SurfaceNet S r c₀) (hc : 0 < c₀)
    {j : Fin N.d → ℕ} (hj : ∀ i, f (j i) = N.b i) :
    ∀ i, 0 < JointPredictor.variance S (f (j i)) := by
  intro i
  have h := N.pos
  rw [hj]
  exact lt_of_lt_of_le (by positivity) (N.integral_sq_lower i)

def cost (M a d total : ℝ) := 2 * total * M^2 + total * (2*M)^2 * 8 / (d*a)

theorem cost_eq {I : Type} [Fintype I] (m : I → ℝ) (total M a d k : ℝ)
    (ht : ∑ i, m i = total) :
    2 * square m (fun _ => M) / k + square m (fun _ => 2*M) / (d*a*k/8) =
      cost M a d total / k := by
  rw [square,square,← Finset.sum_mul,← Finset.sum_mul,ht]
  unfold cost
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The same test coordinates that define the trace index the noisy
observation, posterior, and limiting deterministic prediction. -/
theorem mesh_risk (bl : Inputs.FibreBL) (spin : Inputs.SpinInequalities)
    (N : SurfaceNet (frontier D.val) r c₀) (s n : ℕ)
    {j : Fin N.d → ℕ} (hj : ∀ i, f (j i) = N.b i) (hf : ContinuousObservable F)
    (hU : 0 ≤ U) (hC : 0 ≤ C) (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (hA : A ≤ Real.sqrt k) (large : (8*A / (d*a))^2 ≤ k) :
    let hS := frontier_compact D.property
    let m := masses (frontier D.val) s n
    let ρ := gridRho (frontier D.val) s n
    let b := NetCover.bump hS N s n
    Layer m ρ c B →
    (∀ u, (∑ x, weight ρ x * dirichlet p m x u) ≤ U * ρ u) →
    (∀ i, m i ≠ 0 → row m (torusPair p m k) i ≤ 1/k + A * Real.sqrt k / k^2) →
    Cover m (torusPair p m k) k a d b →
    (∀ i, 0 < ∑ x : Fixed m, m x.val * b i x ^ 2) →
    ∑ x, m x = (surfaceMeasure (frontier D.val)).real univ →
    ∀ G : (Free m → ℝ) → ℝ, Measurable G → (∀ x, |G x| ≤ 1) →
      CoordLip G (fun _ => C * mesh n ^ 3) →
      (∀ φ, F (torusField n s φ) = G (Split.left (fun i => m i = 0) φ)) →
      Prediction.layer p D F n ∘ torusField n s =ᵐ[(periodic p n s).toMeasure]
        onLayer m (layerMean p m (fun _ => mesh n ^ 3 * p.field) G) →
      (∫ φ, (Prediction.layer p D F n (torusField n s φ) -
        predictor 1 (gridParam hS p s f j hf hk n) (gridVector hS s f j n φ))^2
        ∂(periodic p n s).toMeasure) ≤
      cost (24*C*U/c) a d ((surfaceMeasure (frontier D.val)).real univ) / k := by
  intro hS m ρ b geom collar hr cover pos ht G hG hb lip he eq
  have disj : ∀ i l, i ≠ l → ∀ x, b i x * b l x = 0 :=
    fun i l hil => NetCover.bump_mul_eq_zero hS N s n hil
  have hm : Measurable (fun φ => F (torusField n s φ)) := hf.1.comp (measurable_torusField _ _)
  have main := torus_risk bl spin p geom hU hC collar hk ha hd hA hr large cover disj hG hb
    lip hm he (gridVector_measurable hS s f j n) (coordinates N hS s n hj)
    (gridWeight hS s f j hk n) (precision N hS s n hj hk pos)
  refine le_trans (le_of_eq ?_) (main.trans_eq (cost_eq m _ _ _ _ _ ht))
  have par : Posterior.parameters (periodic p n s) (fun φ => F (torusField n s φ))
      (gridVector hS s f j n) (gridWeight hS s f j hk n) =
      gridParam hS p s f j hf hk n := rfl
  refine integral_congr_ae ?_
  filter_upwards [eq] with φ hφ
  simp only [Function.comp_apply] at hφ
  rw [hφ,par]

end NetRisk

end QuarticField
end
