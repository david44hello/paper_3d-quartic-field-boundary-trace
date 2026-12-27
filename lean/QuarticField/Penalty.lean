-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Affine
public import QuarticField.Skeleton

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic MvPolynomial

namespace Surface
variable {I : Type} [Fintype I] (J : I → I → ℝ) (r : I → ℝ) (L : ℝ)

theorem penalty_deriv (hl : 0 < L) (m : I → ℝ) (i y : I) (s : ℝ) :
    HasDerivAt (fun t => penalized J r L m t i y)
      (∑ u, -(m u / 2) * squaredCov J (Affine.move r m s) L i y u) s := by
  have he := Affine.sum_response J 0 r (fun _ => L) 0 m (fun _ => hl)
    (X i * X y) s (fun u => -(m u / 2)) (fun u => X u ^ 2)
    (fun φ => by simp [Affine.slope])
  have h0 (t : ℝ) : Affine.move (0 : I → ℝ) 0 t = 0 := by ext; simp [Affine.move]
  simp only [Affine.law, h0, map_pow, map_mul, eval_X] at he
  exact he

end Surface

namespace Inputs
open Surface

end Inputs

namespace Surface

variable {I : Type} [Fintype I] {J : I → I → ℝ} {L : ℝ}
variable (input : Inputs.PairInequalities) (r : I → ℝ) (sym : ∀ i j, J i j = J j i)
variable (nn : ∀ i j, 0 ≤ J i j) (hl : 0 < L) {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)

include input sym nn hl hm

theorem penalty_antitone (i y : I) : Antitone (fun t => penalized J r L m t i y) := by
  have hd := penalty_deriv J r L hl m i y
  refine antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt) fun s => ?_
  rw [(hd s).deriv]
  exact Finset.sum_nonpos fun u _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (hm _) two_pos.le))
      (input.four I J _ L sym nn hl i y u).1

theorem surface_loss {k : ℝ} (hk : 0 ≤ k) (i y : I) :
    let G := pair J r L
    0 ≤ G i y - penalized J r L m k i y ∧
    G i y - penalized J r L m k i y ≤ k * ∑ u, m u * G i u * G u y := by
  let G := pair J r L
  let A := ∑ u, m u * G i u * G u y
  have h0 : penalized J r L m 0 = G := by simp [penalized, G]
  have ha (x z : I) {s : ℝ} (hs : 0 ≤ s) : penalized J r L m s x z ≤ G x z := by
    rw [← h0]
    exact penalty_antitone input r sym nn hl hm x z hs
  refine ⟨sub_nonneg.mpr (ha _ _ hk), ?_⟩
  have h (s : ℝ) (hs : 0 ≤ s) :
      -A ≤ ∑ u, -(m u / 2) * squaredCov J (Affine.move r m s) L i y u := by
    unfold A
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hf := (input.four I J (Affine.move r m s) L sym nn hl i y u).2
    have hz : pair J (Affine.move r m s) L i u * pair J (Affine.move r m s) L u y ≤
        G i u * G u y :=
      mul_le_mul (ha _ _ hs) (ha _ _ hs) (input.positive I J _ L sym nn hl _ _)
        (input.positive I J _ L sym nn hl _ _)
    have hq : squaredCov J (Affine.move r m s) L i y u ≤ 2 * (G i u * G u y) := by
      linarith only [hf, hz]
    linarith only [mul_le_mul_of_nonneg_left hq (hm u)]
  let F (s : ℝ) := penalized J r L m s i y + s*A
  have hd (s : ℝ) : HasDerivAt F
      ((∑ u, -(m u / 2) * squaredCov J (Affine.move r m s) L i y u) + A) s :=
    (penalty_deriv J r L hl m i y s).add (hasDerivAt_mul_const A)
  have hmono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ =>
        (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]
    exact neg_le_iff_add_nonneg.mp (h s (interior_subset hs))
  have hF := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show k ∈ Ici 0 from hk) hk
  simp only [F, h0, zero_mul, add_zero] at hF
  exact sub_le_iff_le_add'.mpr hF

end Surface

end QuarticField
end
