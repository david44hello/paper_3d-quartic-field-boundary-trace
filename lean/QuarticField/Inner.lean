-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CriticalError
public import QuarticField.CriticalVariance
public import QuarticField.RestrictedMoment
public import QuarticField.PhaseCriterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open Cut Inputs LatticeGibbs.Quartic PeriodicMass Threshold QuarticField.Geometry
variable {n s R : ℕ} {p : Parameters} {G : Site → ℝ} {U C : ℝ}

def critLaw (p : Parameters) (n s : ℕ) :=
  volumeLaw (V := Torus n s) (interaction n adj) 0 (mesh n) p.coupling (bareCritical p n)

theorem periodic_eq (p : Parameters) (n s : ℕ) :
    (torus p s n (adjusted p n)).toMeasure = critLaw p n s := by
  have hb : ({p with mass := adjusted p n, field := 0} : Parameters).bare n =
      bareCritical p n := by
    simp only [Parameters.bare, adjusted]; ring
  have hz : (fun _ : Torus n s => mesh n^3 * (0:ℝ) + 0) = 0 := by ext; simp
  unfold torus periodic QuarticField.law
  simp only [coe_gibbsLaw, diagonal, hb, hz]
  rfl

theorem law_prob (p : Parameters) (n s : ℕ) : IsProbabilityMeasure (critLaw p n s) := by
  rw [← periodic_eq]; infer_instance

def localAvg (n s R : ℕ) (hR : 8 ≤ R) (hs : 8*R ≤ side s) (φ : Torus n s → ℝ) :=
  mean (fun i => φ (sites n s R hR hs i).val)

variable (hR : 8 ≤ R) (hs : 8*R ≤ side s)

theorem good_contribution (spin : SpinInequalities) (add : AddBonds) (meanAdd : EnlargeMean)
    (hc : 0 ≤ C) (hG : ∀ z, 0 ≤ G z)
    (hg : ∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z)))
    (hA : spatialScale G n R ≤ C / R)
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U)) :
    (∫ φ in goodEvent n s R, localAvg n s R hR hs φ ^ 2 ∂critLaw p n s) ≤ C/R + U^2 := by
  let J := interaction n (@adj (ZMod (period n s)) _)
  let r := fun _ : Torus n s => 6*mesh n + mesh n^3*bareCritical p n
  let l := fun _ : Torus n s => p.coupling * mesh n ^ 3
  let A := inner (n := n) (s := s) R
  let u := sites n s R hR hs
  have hl : ∀ i, 0 < l i := fun _ => mul_pos p.positive (pow_pos (mesh_pos _) _)
  have hi : Integrable (fun φ => weight J 0 r l φ * localAvg n s R hR hs φ ^ 2) := by
    let poly : MvPolynomial (Torus n s) ℝ :=
      MvPolynomial.C ((Fintype.card (Box (half n R)) : ℝ)⁻¹) * ∑ i, MvPolynomial.X (u i).val
    convert integrable_weight_mul_eval J 0 r l hl (poly ^ 2) using 1
    funext φ
    simp only [poly, map_pow, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    unfold localAvg mean u
    ring
  refine Split.on_good A J 0 r l (Cut.bonds_symm n) hl (good_measurable n s R)
    (F := fun φ => localAvg n s R hR hs φ ^ 2) (fun _ => sq_nonneg _) hi (by positivity) ?_
  intro y hy
  have he (x : Core n s R → ℝ) : localAvg n s R hR hs (Split.join A x y) =
      mean (fun w => x (u w)) := by
    unfold localAvg
    exact congrArg mean (funext fun w => Split.join_left A x y (u w))
  unfold Split.kernel
  simp_rw [he]
  exact conditioned_bound hR hs spin add meanAdd hc hG hg hA hu hy

include hR hs in
theorem spatial_estimate (spin : SpinInequalities) (four : PairInequalities)
    (add : AddBonds) (meanAdd : EnlargeMean) (hc : 0 ≤ C) (hm : mesh n ≤ 1)
    (hb : -C ≤ mesh n * bareCritical p n) (hG : ∀ z, 0 ≤ G z)
    (hg : ∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z)))
    (hA : spatialScale G n R ≤ C / R)
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U)) :
    spatialSecond p (adjusted p n) n s ≤ C/R + U^2 + remainder (secondConstant p.coupling C) R n := by
  let I := Box (half n R)
  let u := fun j : I => (sites n s R hR hs j).val
  let J := interaction n (@adj (ZMod (period n s)) _)
  have : Nonempty I := ⟨Geometry.center _⟩
  have : IsProbabilityMeasure (critLaw p n s) := law_prob p n s
  have ha := mesh_pos n
  have nn : ∀ i j, 0 ≤ J i j := Cut.bonds_nonneg n
  have sym : ∀ i j, J i j = J j i := Cut.bonds_symm n
  have row : ∀ i, ∑ j, J i j ≤ 6*mesh n := fun i => Cut.bonds_le _ _ _
  have comp := spin.finite _ J _ _ (bareCritical p n) ha p.positive sym nn
  have bad := critical_bad ha hm p.positive hc hb sym nn row comp
    (shell n s R)
  have hbad := (measureReal_mono (μ := critLaw p n s) (bad_subset n s R) (measure_ne_top _ _)).trans bad
  have hgood := good_contribution hR hs spin add meanAdd hc hG hg hA hu
  have h4 := fourth_local four ha hm p.positive hc hb sym nn row u
  have hi (d : ℕ) : Integrable (fun φ => localAvg n s R hR hs φ ^ d) (critLaw p n s) := by
    rw [← periodic_eq]
    exact local_integrable _ _ u d
  have hx := spatial_le p (adjusted p n) u
  rw [periodic_eq] at hx
  exact hx.trans ((exceptional (Y := localAvg n s R hR hs) (hi 2) (hi 4) ha h4 _
    (goodEvent_measurable n s R) hbad hgood).trans
      (add_le_add le_rfl (remainder_bound _ _ _ _ hm)))

/-- Section 7.2. All tori with L ≥ 8R satisfy the estimate on the same
mesh tail. The argument uses only free exhaustion at the critical point,
not a torus estimate with a side-dependent mesh threshold. -/
theorem inner_cube (spin : SpinInequalities) (four : PairInequalities)
    (add : AddBonds) (meanAdd : EnlargeMean) (hz : CriticalScales p) :
    Threshold.innerCube p := by
  obtain ⟨C,hC,h⟩ := hz
  refine ⟨C+8*C^2, ?_⟩
  filter_upwards [eventually_ge_atTop 8] with R hR
  refine ⟨remainder (secondConstant p.coupling C) R,
    remainder_small R (constant_pos _ _), ?_⟩
  filter_upwards [h,mesh_small.eventually (gt_mem_nhds zero_lt_one)] with n hn ha
  obtain ⟨hb,G,hG,hg,hA,hu⟩ := hn
  have hq : 1 ≤ R/4 := by omega
  obtain ⟨U,hU,hU'⟩ := hu (R/4) hq
  have hq' : 0 < ((R/4:ℕ):ℝ) := by exact_mod_cast hq
  have hr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hscale : (R:ℝ) ≤ 8*((R/4:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 8*(R/4) by omega)
  have hupp : U^2 ≤ 8*C^2/R := by
    refine hU'.trans ((mul_le_mul_of_nonneg_left (hA _ hq) hC.le).trans ?_)
    rw [← mul_div_assoc,div_le_div_iff₀ hq' hr]
    linarith only [mul_le_mul_of_nonneg_left hscale (sq_nonneg C)]
  intro s hs
  exact (spatial_estimate hR hs spin four add meanAdd hC.le ha.le hb hG hg
    (hA R (by omega)) hU).trans (add_le_add (by rw [add_div]; exact add_le_add le_rfl hupp) le_rfl)

end Critical

end QuarticField
end
