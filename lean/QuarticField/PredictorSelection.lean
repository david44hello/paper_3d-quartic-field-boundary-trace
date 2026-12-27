-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.UnboundedReduction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open Denoise
namespace GridPatch
open BoundedContinuousFunction
variable {d : ℕ}

/-- One compact set at a time suffices. A single member of the family
approximates a subsequence uniformly on the chosen compact set. -/
theorem select {K : Set (Vec d)} (hk : IsCompact K) (g : ℕ → Vec d → ℝ)
    (hb : ∀ n z, |g n z| ≤ 1) {L : ℝ} (hl : ∀ n x y, dist (g n x) (g n y) ≤ L * dist x y)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∃ g' : Vec d → ℝ, Continuous g' ∧
      (∀ x, |g' x| ≤ 1) ∧ ∀ᶠ n in atTop, ∀ x ∈ K, |g (τ n) x - g' x| ≤ δ := by
  have lim : Tendsto (fun t => L * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul L
  have heq := Metric.uniformEquicontinuous_of_continuity_modulus (fun t => L*t) lim g
    (fun x y i => hl i x y)
  have hc (n) := (heq.uniformContinuous n).continuous
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let G := fun n => mkOfCompact (⟨fun x : K => g n x.val,
    (hc n).comp continuous_subtypeVal⟩ : C(K,ℝ))
  have hu : UniformEquicontinuous ((↑) : range G → K → ℝ) := by
    apply Metric.uniformEquicontinuous_of_continuity_modulus (fun t => L*t) lim
    rintro x y ⟨_,n,rfl⟩
    exact hl n x.val y.val
  have compact := arzela_ascoli (Icc (-1:ℝ) 1) isCompact_Icc (range G)
    (fun _ x ⟨n,h⟩ => by subst_vars; exact abs_le.mp (hb n x.val)) hu.equicontinuous
  obtain ⟨u,_,τ,hτ,hlim⟩ := compact.tendsto_subseq
    (x := G) (fun n => subset_closure (mem_range_self n))
  have close := hlim.eventually (Metric.ball_mem_nhds u (half_pos hd))
  obtain ⟨i,hi⟩ := close.exists
  refine ⟨τ,hτ.tendsto_atTop,g (τ i),hc _,hb _,?_⟩
  filter_upwards [close] with n hn
  intro x hx
  have h := dist_coe_le_dist (f := G (τ n)) (g := G (τ i)) (⟨x,hx⟩ : K)
  rw [← Real.dist_eq]
  exact h.trans ((dist_triangle_right _ _ u).trans (by
    have h₁ : dist (G (τ i)) u < δ/2 := hi
    have h₂ : dist (G (τ n)) u < δ/2 := hn
    linarith))

theorem transfer_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hv : Measurable V) (bv : ∀ x, |V x| ≤ 1)
    {Z : Ω → Vec d} (hz : Measurable Z) {g g' : Vec d → ℝ}
    (hg : Continuous g) (bg : ∀ z, |g z| ≤ 1) (bg' : ∀ z, |g' z| ≤ 1)
    {ε : ℝ} (he : 0 < ε) {K : Set (Vec d)} (hk : IsCompact K)
    (ht : μ.real (Z ⁻¹' Kᶜ) ≤ ε/16) (hu : ∀ z ∈ K, |g z - g' z| ≤ ε/16)
    (herr : (∫ x, (V x - g (Z x))^2 ∂μ) ≤ ε/2) :
    (∫ x, (V x - g' (Z x))^2 ∂μ) ≤ ε := by
  let E := Z ⁻¹' Kᶜ
  have hE : MeasurableSet E := hz hk.isClosed.measurableSet.compl
  have hsq {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : (u-v)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub u v).trans (add_le_add hu hv)) 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hi : Integrable (fun x => (V x - g (Z x))^2) μ :=
    Integrable.of_bound ((hv.sub (hg.measurable.comp hz)).pow_const 2).aestronglyMeasurable
      4 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hsq (bv x) (bg _))
  have h₁ : Integrable (fun x => (V x - g (Z x))^2 + ε/4) μ :=
    hi.add (integrable_const (ε/4))
  have h₂ := (integrable_const (μ := μ) (4:ℝ)).indicator hE
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (h₁.add h₂)
    (ae_of_all _ fun x => ?_)).trans ?_
  · simp only [Pi.add_apply]
    by_cases h : Z x ∈ K
    · rw [indicator_of_notMem (show x ∉ E from not_not.mpr h),add_zero]
      have h0 : |2*V x - g (Z x) - g' (Z x)| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (bv x)),(abs_le.mp (bg (Z x))),(abs_le.mp (bg' (Z x)))]
      have h3 := mul_le_mul (hu _ h) h0 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h3
      linarith only [(abs_le.mp h3).2]
    · rw [indicator_of_mem (show x ∈ E from h) _]
      exact (hsq (bv x) (bg' _)).trans (by linarith [sq_nonneg (V x - g (Z x))])
  · change (∫ x, ((V x - g (Z x))^2 + ε/4) + E.indicator (fun _ => (4:ℝ)) x ∂μ) ≤ _
    rw [integral_add h₁ h₂,integral_add hi (integrable_const _),
      integral_indicator hE,setIntegral_const,smul_eq_mul,integral_const,probReal_univ,one_smul]
    change μ.real E ≤ ε/16 at ht
    linarith

end GridPatch

end QuarticField
end
