-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Convolution

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Finset Real
variable {n s r : ℕ} {m ρ : Torus n s → ℝ} {c D C : ℝ} {p : Parameters}

theorem Layer.restrict {I : Type} [Fintype I] (h : Layer m ρ c D) {F : I → Torus n s}
    (hf : Function.Injective F) (x : Torus n s) (t : ℝ) :
    ballMass (fun i => m (F i)) (fun i => distance x (F i) + mesh n) t ≤ D * t^2 := by
  refine le_trans ?_ (h.mass x t)
  unfold ballMass
  rw [← sum_image (f := m) hf.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => h.nonneg i)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hi).2⟩

theorem box_bound (add : Inputs.AddBonds) (hb : PairControl p n s C) (x : Torus n s)
    (hr : extent n r ≤ 1/2) (u v : Box r) :
    cubePair p n r u v * (distance (Geometry.chart x u) (Geometry.chart x v) + mesh n) ≤ C :=
  (mul_le_mul_of_nonneg_right (embed_free add p x hr u v)
    (add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le)).trans (hb.bound _ _)

/-- Correlation loss when the penalty is applied in a box whose
physical half-side is at most 2/k. -/
theorem cube_loss (spin : Inputs.PairInequalities) (add : Inputs.AddBonds)
    (h : Layer m ρ c D) (hb : PairControl p n s C) {k : ℝ} (hk : 0 < k)
    (hr : extent n r ≤ 1/2) (he : extent n r ≤ 2/k)
    (x : Torus n s) (w : Box r) (hy : distance x (Geometry.chart x w) + mesh n ≤ 1/k) :
    let t := distance x (Geometry.chart x w) + mesh n
    cubePair p n r (Geometry.center r) w - cubePenalty p m k x r (Geometry.center r) w ≤
      k * (8*C^2*D*(1 + (log (5/k) - log t))) := by
  let F := Geometry.chart (r := r) x
  let y := F w
  let t := distance x y + mesh n
  let b := fun i => distance x (F i) + mesh n
  let d := fun i => distance y (F i) + mesh n
  have hx : F (Geometry.center r) = x := at_center _ _
  have ha := mesh_pos n
  have hl := mul_pos p.positive (pow_pos ha 3)
  have h' := (surface_loss spin (fun _ => diagonal p n)
    (cube_bonds_symm n r) (cube_bonds_nn n r) hl (m := fun u => m (F u))
    (fun u => h.nonneg _) hk.le (Geometry.center r) w).2
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  have ht : t ≤ 1/k := hy
  have h5 : t ≤ 5/k := ht.trans (div_le_div_of_nonneg_right (by norm_num) hk.le)
  have hb' (i) : b i ≤ 4/k := (chart_near x hr i).trans (by
    simp only [div_eq_mul_inv] at he ⊢; linarith)
  have hd' (i) : d i ≤ 5/k := by
    have hxy := triangle y x (F i)
    rw [distance_symm y x] at hxy
    have hbi := hb' i
    unfold t at ht
    unfold b at hbi
    unfold d
    simp only [div_eq_mul_inv] at ht hbi ⊢
    linarith
  have htr (i) : t ≤ b i + d i := by
    have hxy := triangle x (F i) y
    rw [distance_symm (F i) y] at hxy
    unfold t b d
    linarith
  have hg (i j : Box r) : 0 ≤ cubePair p n r i j :=
    spin.positive _ _ _ _ (cube_bonds_symm n r) (cube_bonds_nn n r) hl i j
  have hgb (i) : cubePair p n r (Geometry.center r) i * b i ≤ C := by
    unfold b
    rw [← hx]
    exact box_bound add hb x hr _ _
  have hgd (i) : cubePair p n r i w * d i ≤ C := by
    unfold d
    rw [distance_symm]
    exact box_bound add hb x hr _ _
  exact mixed_sum ha (show mesh n ≤ t from le_add_of_nonneg_left (Real.sqrt_nonneg _))
    h5 h.nn (fun i => h.nonneg (F i)) (fun i => le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (fun i => le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (fun i => (hb' i).trans (div_le_div_of_nonneg_right (by norm_num) hk.le))
    hd' htr (hg (Geometry.center r)) (fun i => hg i w) hgb hgd
    (h.restrict (chart_inj x hr) x) (h.restrict (chart_inj x hr) y)

end Surface

end QuarticField
end
