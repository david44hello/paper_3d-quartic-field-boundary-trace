-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedLimits

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Bump
open Critical PeriodicMass QuarticField.Geometry
open LatticeGibbs.Quartic

/-- One fixed test works on all the even tori. The plateau has a
positive physical volume independent of the mesh. -/
def Plateau (f : Test) :=
  (∀ x, 0 ≤ f x) ∧ tsupport f ⊆ Metric.closedBall 0 (1/2 : ℝ) ∧
    ∀ x, ‖x‖ ≤ 1/4 → f x = 1

theorem exists_plateau : ∃ f, Plateau f := by
  have hsub : Metric.closedBall (0:Space) (1/4 : ℝ) ⊆ Metric.ball 0 (1/2 : ℝ) :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨u,hu,hrange,hsp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) Metric.isOpen_ball Metric.isClosed_closedBall hsub
  have hs : tsupport u ⊆ Metric.closedBall (0:Space) (1/2 : ℝ) := by
    rw [tsupport,hsp]
    exact Metric.closure_ball_subset_closedBall
  have hc : HasCompactSupport u :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨⟨u,hu,hc,fun _ _ => trivial⟩,fun x => (hrange (Set.mem_range_self x)).1, hs, ?_⟩
  intro x hx
  exact (hone x).mp (by simpa [Metric.mem_closedBall] using hx)

theorem mass_lower {f : Test} (h : Plateau f) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset Site} (hs : ∀ z : Site, f (point n z) ≠ 0 → z ∈ S) :
    (1/4 : ℝ)^3 ≤ mesh n^3 * ∑ z ∈ S, f (point n z) := by
  let r : ℕ := 2^(n-1)
  have eq : mesh n * (r:ℝ) = 1/4 := by
    rw [mesh, show n+1 = n-1+2 by omega, pow_add]
    unfold r
    push_cast
    rw [inv_pow]
    field_simp
    norm_num
  have ha := mesh_pos n
  have he (z) (hz : z ∈ Geometry.cube r) : f (point n z) = 1 := by
    apply h.2.2
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    intro i
    rw [← eq, point, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hi := radius_le.mp ((Geometry.mem_cube _ _).mp hz) i
    have hi' : |z i| ≤ (r:ℤ) := by rw [abs_le]; omega
    exact_mod_cast hi'
  have hsub : Geometry.cube r ⊆ S := fun z hz => hs z (by rw [he z hz]; norm_num)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => f (point n z)) hsub
    (fun z _ _ => h.1 _)
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, Geometry.cube_card] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_pos ha 3).le)
  rw [← eq, mul_pow]
  have hpow := Nat.pow_le_pow_left (show r ≤ 2*r+1 by omega) 3
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) (pow_pos ha 3).le

variable {I : Type} [Fintype I] {n s : ℕ}

def linear (w : I → ℝ) (u : I → Torus n s) (φ : Torus n s → ℝ) := ∑ i, w i * φ (u i)

theorem translate_linear (w : I → ℝ) (u : I → Torus n s) (φ : Torus n s → ℝ) :
    mean (fun z => linear w u (fun i => φ (z+i))) =
      (∑ i, w i) * mean φ := by
  have he (i : I) : (∑ z, φ (z + u i)) = ∑ z, φ z := Equiv.sum_comp (Equiv.addRight (u i)) φ
  unfold mean linear
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, he, ← Finset.sum_mul]
  ring

theorem square_integrable (p : Parameters) (m : ℝ) (w : I → ℝ) (u : I → Torus n s) :
    Integrable (fun φ => linear w u φ ^ 2) (torus p s n m).toMeasure := by
  let P := ∑ i, MvPolynomial.C (w i) * MvPolynomial.X (u i)
  change Integrable _ (gibbsMeasure (interaction n adj)
    (fun _ : Torus n s => mesh n^3*0+0)
    (fun _ => diagonal {p with mass := m, field := 0} n) (fun _ => p.coupling*mesh n^3))
  convert integrable_eval (interaction n adj) (fun _ : Torus n s => mesh n^3*0+0)
    (fun _ => diagonal {p with mass := m, field := 0} n) (fun _ => p.coupling*mesh n^3)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) (P^2) using 1
  funext φ
  simp [P, linear]

/-- Project onto the constant mode by translating an arbitrary smear. -/
theorem projection (p : Parameters) (m : ℝ) (w : I → ℝ) (u : I → Torus n s) :
    (∑ i, w i)^2 * Threshold.spatialSecond p m n s ≤
      ∫ φ, linear w u φ ^ 2 ∂(torus p s n m).toMeasure := by
  let ν := (torus p s n m).toMeasure
  let Y := fun (φ : Torus n s → ℝ) z => linear w u (fun i => φ (z+i))
  have hi (z : Torus n s) (_ : z ∈ Finset.univ) :
      Integrable (fun φ => Y φ z ^ 2) ν :=
    square_integrable p m w (fun i => z+u i)
  have hm : Integrable (fun φ => mean (fun z => Y φ z ^ 2)) ν :=
    (integrable_finsetSum _ hi).div_const _
  have hb (φ : Torus n s → ℝ) : (∑ i, w i)^2 * (mean φ)^2 ≤ mean (fun z => Y φ z ^ 2) := by
    rw [← mul_pow, ← translate_linear w u φ]
    exact mean_sq (Y φ)
  rw [spatial_eq, ← integral_const_mul]
  refine (integral_mono ((local_integrable p m (fun x : Torus n s => x) 2).const_mul _) hm hb).trans_eq ?_
  have eq (z) : (∫ φ, Y φ z ^ 2 ∂ν) = ∫ φ, linear w u φ ^ 2 ∂ν :=
    translation p s n m z (fun φ => linear w u φ^2)
  change (∫ φ, (∑ z, Y φ z ^ 2) / Fintype.card (Torus n s) ∂ν) = _
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_pos.ne'

end Bump

end QuarticField
end
