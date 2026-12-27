-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FreeLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace FieldTilt
open Real
variable {p : Parameters} {s : ℕ} {Q : State}

/-- Uniform absolute continuity on the approximating mesh sequence.
Truncation and the square moment control all events simultaneously. -/
theorem uniform_ac (hw : Inputs.ChartMoments p) (hq : Reference (zero p) s Q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ E : Set Field,
    (torusState (zero p) n s).toMeasure.real E ≤ δ →
      (torusState p n s).toMeasure.real E ≤ ε := by
  let P := fun n => torusState (zero p) n s
  let L := linear p.field s
  let D := fun X => exp (L X)
  have hl := linear_local p.field s
  have hd : Weak.Local D := ⟨hl.1.exp, fun _ _ hx hy h => (hl.2 _ _ hx hy h).rexp⟩
  have hpos (X) : 0 < D X := exp_pos _
  have hc := Weak.cap_obs hd (fun x => (hpos x).le) zero_le_one
  let a := (∫ X, Weak.cap D 1 X ∂Q.toMeasure) / 2
  have ha : 0 < a := by
    apply half_pos
    have hn : ∀ x, 0 ≤ Weak.cap D 1 x := fun x => le_min (hpos x).le zero_le_one
    rw [integral_pos_iff_support_of_nonneg hn (Weak.obs_int (P := Q) hc)]
    have huniv : Function.support (Weak.cap D 1) = Set.univ := by
      ext x; simp [Function.mem_support, (lt_min (hpos x) one_pos).ne',Weak.cap]
    rw [huniv,measure_univ]; exact one_pos
  have ha' : a < ∫ X, Weak.cap D 1 X ∂Q.toMeasure := by unfold a at *; linarith
  obtain ⟨B,hB⟩ := moment p hw s
  let k := (2*(|B| + 1))/(ε*a)
  have hk : 0 < k := by unfold k; positivity
  let δ := ε*a/(2*k)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hB,(hq.2.2.2 _ hc).eventually (lt_mem_nhds ha')] with n hn hn'
  let μ := (P n).toMeasure
  have h2 : Integrable (fun x => D x ^ 2) μ := squared p n s
  have hi := ((memLp_two_iff_integrable_sq hd.1.aestronglyMeasurable).mpr h2).integrable
    (by norm_num)
  have hz : a ≤ ∫ x, D x ∂μ := hn'.le.trans (integral_mono (Weak.obs_int hc) hi
    (fun _ => min_le_left _ _))
  intro E hE
  have hbad : (∫ x in E, D x ∂μ) ≤ ε * a := by
    have hle (x) : D x ≤ k + D x^2/k := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hk]
      nlinarith only [sq_nonneg (D x-k/2),sq_nonneg k]
    refine (integral_mono hi.integrableOn
      ((integrable_const k).add (h2.integrableOn.div_const k)) hle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (h2.integrableOn.div_const _),setIntegral_const,
      smul_eq_mul,integral_div]
    have h1 : μ.real E * k ≤ ε*a/2 :=
      (mul_le_mul_of_nonneg_right hE hk.le).trans_eq (by unfold δ; field_simp)
    have h3 : B/k ≤ ε*a/2 := by
      rw [div_le_iff₀ hk]
      have h4 : ε*a/2*k = |B|+1 := by unfold k; field_simp
      rw [h4]; linarith only [le_abs_self B]
    have h4 := div_le_div_of_nonneg_right
      ((setIntegral_le_integral h2 (ae_of_all _ (fun _ => sq_nonneg _)) (s := E)).trans hn) hk.le
    linarith only [h1,h3,h4]
  rw [measureReal_def,pushed,tilted_apply_eq_ofReal_integral, integral_div]
  apply ENNReal.toReal_le_of_le_ofReal he.le
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (ha.trans_le hz)).mpr
    (hbad.trans (mul_le_mul_of_nonneg_left hz he.le)))

end FieldTilt

end QuarticField
end
