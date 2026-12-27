-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.DistanceBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered LatticeGibbs.Quartic
variable {n s : ℕ} {p : Parameters} {A : Torus n s → Prop}
  {L : In A → Prop} {w : ℝ} {C : Finset Space}

/-- Marked sites together with periodic lifts into the covering cubes. -/
def Covered (L : In A → Prop) (C : Finset Space) (w : ℝ) :=
  ∀ i : Out L, ∃ u, Critical.wrap n s u = i.val.val ∧ ∃ c ∈ C, dist (point n u) c ≤ w/2

/-- Fixed pins may touch the marked set. Only sites that change must
stay at distance at least w from each cube, in every periodic lift. -/
def Far (C : Finset Space) (w : ℝ) (y y' : Out A → ℝ) :=
  ∀ j, y j ≠ y' j → ∀ u, Critical.wrap n s u = j.val →
    ∀ c ∈ C, 3*w/2 ≤ dist (point n u) c

theorem Far.symm {y y' : Out A → ℝ} (h : Far C w y y') : Far C w y' y :=
  fun i hi => h i (Ne.symm hi)

/-- Integrate out all the unmarked spins in A with the cut. The remaining
factor supported only on the outer data is deliberately left out. -/
def markedMass (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) (y : Out A → ℝ) :=
  fibre L (Jl A (interaction n adj)) (source A (interaction n adj) h y)
    (quad p n _) (quartic p n _) (mesh n) x

def MarkedBound (p : Parameters) (n : ℕ) (w D : ℝ) :=
  ∀ s (A : Torus n s → Prop) (L : In A → Prop) (C : Finset Space), Covered L C w →
    ∀ h : Torus n s → ℝ, Cut.FieldCap (interaction n adj) h (mesh n) →
    ∀ y ∈ rangeSet (Out A) (mesh n), ∀ y' ∈ rangeSet (Out A) (mesh n), Far C w y y' →
    ∀ x ∈ rangeSet (Out L) (mesh n), ∀ x' ∈ rangeSet (Out L) (mesh n),
    let F := markedMass p L h
    F x y * F x' y' ≤ Real.exp (D*C.card) * (F x y' * F x' y)

theorem marked_mass_pos (p : Parameters) (L : In A → Prop) (h : Torus n s → ℝ)
    (x : Out L → ℝ) (y : Out A → ℝ) : 0 < markedMass p L h x y :=
  mul_pos (partition_positive p n (markedJ L) (fun u v => markedSource L h u v) x y)
    (weight_pos _ _ _ _ _)

/-- For the marked sites the effective fields agree, since the two
exterior values coincide at every neighbour. -/
theorem right_eq {k : ℕ} (hr : 8*mesh k ≤ 1/4) (hn : mesh n ≤ 1/4) (hk : k ≤ n)
    {m : ℕ} (part : Out L → Fin m) (z : Fin m → Site)
    (hi : ∀ i, ‖point n (offset (z (part i)) i.val.val)‖ ≤ mesh k)
    (h : Torus n s → ℝ) {y y' : Out A → ℝ}
    (ho : ∀ i j, y j ≠ y' j → 8*mesh k < ‖point n (offset (z i) j.val)‖) :
    right L (source A (interaction n adj) h y) =
      right L (source A (interaction n adj) h y') := by
  funext i
  refine congrArg (h i.val.val + ·) (Finset.sum_congr rfl ?_)
  intro j _
  by_cases hj : y j = y' j
  · rw [hj]
  rw [no_edge hr hn hk (hi i) (ho (part i) j hj).le,zero_mul,zero_mul]

theorem marked_bound (spin : Inputs.SpinInequalities) (ext : Layer.Extremum p)
    (thin : Layer.ThinBoxes p) (ins : Layer.Insertion p) (hw : 0 < w) (_hw' : w ≤ 1/4) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ n in atTop, MarkedBound p n w D := by
  obtain ⟨k,hwk,hr,B,hb,hfour⟩ := choose_scale ext thin ins hw
  obtain ⟨d,hcov⟩ := lattice_piece_net w (mesh_pos k)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨d*(Real.log 4+B),by positivity,?_⟩
  filter_upwards [partition_bound spin hr hb hfour d, eventually_ge_atTop k,
    Cut.mesh_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hpart hk hn
  intro s A L C cov h cap y hy y' hy' far x hx x' hx'
  obtain ⟨m,z,hm,net,hz⟩ := hcov n C
  have pieces (i : Out L) : ∃ t, ‖point n (offset (z t) i.val.val)‖ ≤ mesh k := by
    obtain ⟨u,hu,hc⟩ := cov i
    obtain ⟨t,ht⟩ := net u hc
    exact ⟨t,by rw [← hu]; exact offset_wrap_le hr hn.le ht⟩
  choose part hi using pieces
  have ho (i : Fin m) (j : Out A) (hj : y j ≠ y' j) :
      8*mesh k < ‖point n (offset (z i) j.val)‖ := by
    obtain ⟨c,hc,hz'⟩ := hz i
    let u := offset (z i) j.val + z i
    have hu := (far j hj u (wrap_offset_add _ _) c hc).trans
      (dist_triangle (point n u) (point n (z i)) c)
    unfold u at hu
    rw [dist_offset_add] at hu
    linarith only [hu,hz',hwk,hw]
  have he := right_eq hr hn.le hk part z hi h ho
  let W := fun y => outside L (Jl A (interaction n adj)) (source A (interaction n adj) h y)
    (quad p n _) (quartic p n _)
  have hwgt : W y' = W y := by unfold W outside; rw [he]
  have hp (v) : 0 < W y v := weight_pos _ _ _ _ _
  have bound := hpart s A L h cap m C.card part z hm hi x hx x' hx' y hy y' hy' ho
  let F := markedZ p L h
  let M := Real.exp ((d*(Real.log 4+B))*C.card)
  change F x y * W y x * (F x' y' * W y' x') ≤ M * (F x y' * W y' x * (F x' y * W y x'))
  rw [hwgt,mul_mul_mul_comm,mul_mul_mul_comm (F x y'),← mul_assoc M]
  exact mul_le_mul_of_nonneg_right bound (mul_pos (hp x) (hp x')).le

end Comparison

end QuarticField
end
