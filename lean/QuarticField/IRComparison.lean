-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BarrierPair

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open QuarticField.Geometry Surface Inputs Threshold PeriodicMass

variable {n s m : ℕ} {K δ P H : ℝ} {p : Parameters}

def penalty (K δ : ℝ) := 6*K/δ^3
def diagLoss (K P δ : ℝ) := (3*K+P)/δ + 2*K/δ
def excess (K P H δ : ℝ) (s : ℕ) := 2 * loss (size K s) H (penalty K δ) (diagLoss K P δ)
def error (K P H δ : ℝ) (s : ℕ) := diagLoss K P δ + excess K P H δ s

theorem row_identity (p : Parameters) (x : Torus n s) :
    mesh n ^ 3 * (∑ y, base p n s x y) = chi p p.mass n s := by
  simp_rw [base_eq]
  have he := row_invariant p s n p.mass x
  unfold torus at he
  unfold chi susceptibility
  rw [he]

theorem S_nn (p : Parameters) (spin : PairInequalities) (x y : Torus n s) :
    0 ≤ base p n s x y :=
  spin.positive _ _ _ _ (Cut.bonds_symm n) (Cut.bonds_nonneg n)
    (mul_pos p.positive (pow_pos (mesh_pos n) 3)) _ _

/-- Real-space pair estimate using a mean of Dirichlet tests over m
consecutive radii. All constants are displayed before the mesh limit. -/
theorem finite_comparison (spin : PairInequalities) (add : AddBonds)
    (dom : GaussianDomination p) (hk : 0 < K) (hP : 0 ≤ P) (hδ : 0 < δ)
    (hm : 0 < m) (hd : δ ≤ mesh n * m) (hs : extent n m ≤ 1/2)
    (hχ : chi p p.mass n s ≤ H)
    (hc : ∀ w : Box m, mesh n * Geometry.radius w.val ≤ extent n m / 2 →
      green n w.val - cubePair p n m (Geometry.center m) w ≤ P / extent n m)
    (h : ∀ x : Torus n s, ∀ i : Fin m, ∃ v, Column x (m+i.val) K v) :
    ∀ x y : Torus n s,
    |base p n s x y - green n (lift x y)| ≤ error K P H δ s ∧
      base p n s x y ≤ W K x y + excess K P H δ s := by
  choose V hV using h
  let g := base p n s
  let v := fun x => smoothed (V x)
  have ha := mesh_pos n
  have hH := (PeriodicMass.nonneg p s n p.mass).trans hχ
  have hA : 0 ≤ size K s := by unfold size; positivity
  have hF : 0 ≤ penalty K δ := by unfold penalty; positivity
  have hD : 0 ≤ diagLoss K P δ := by unfold diagLoss; positivity
  have hE : 0 ≤ excess K P H δ s := by unfold excess loss; positivity
  have hfirst (x : Torus n s) : ∃ u, Column x m K u := by
    exact ⟨V x ⟨0, hm⟩, hV x ⟨0, hm⟩⟩
  have hlo (x y : Torus n s) := lower spin add hk hP hδ hd hs hfirst hc x y
  have hr (i : Fin m) : δ ≤ extent n (m+i.val) := by
    unfold extent
    push_cast
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) i.val)]) ha.le)
  have hv (x y : Torus n s) : v x y ≤ green n (lift x y) + 2*K/δ :=
    mean_le hm _ (fun i => (hV x i).compare hk hδ (hr i) y)
  have hv' (x y : Torus n s) : v y x ≤ green n (lift x y) + 2*K/δ :=
    mean_le hm _ (fun i => reverse_cutoff hk hδ hd hs x y (hV y i) (hr i))
  have hmaj (x y : Torus n s) : v x y ≤ W K x y := (smooth_nn hk hm (hV x) y).2
  have test : TestBounds (interaction n adj) g v (W K) (mesh n ^ 3)
      H (size K s) (penalty K δ) (diagLoss K P δ) := by
    refine ⟨pow_pos ha _, fun x => (row_identity p x).trans_le hχ,
      fun x y => (smooth_nn hk hm (hV x) y).1, hmaj, W_symm _, W_square hk, ?_,
      fun x y => smooth_error hk hm hδ hd (hV x) y⟩
    intro x
    unfold diagLoss g
    linarith only [hlo x x, hv x x]
  intro x y
  have ht : base p n s x y ≤ (v x y + v y x)/2 + excess K P H δ s :=
    test.compare (dom n s) (Surface.pair_symm _ _ _) (S_nn p spin) hA hH hF hD x y
  have hd1 : 0 ≤ 2*K/δ := by positivity
  have hd2 : 0 ≤ (3*K+P)/δ := by positivity
  have hu := hmaj y x
  rw [W_symm] at hu
  refine ⟨abs_le.mpr ?_, by linarith only [ht,hu,hmaj x y]⟩
  unfold error diagLoss
  constructor <;> linarith only [ht,hlo x y,hv x y,hv' x y,hE,hd1,hd2]

end Infrared

end QuarticField
end
