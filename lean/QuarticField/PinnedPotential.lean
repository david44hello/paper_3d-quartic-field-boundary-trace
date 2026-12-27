-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairLemma
public import QuarticField.Coarse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Inputs
variable {n s r : ℕ}
  {p : Parameters} {m ρ : Torus n s → ℝ} {c D C : ℝ}

abbrev Off (m : Torus n s → ℝ) := {i // m i = 0}

def freePart (p : Parameters) (m : Torus n s → ℝ) :=
  pair (I := Off m) (fun i j => interaction n adj i.val j.val) (fun _ => diagonal p n)
    (p.coupling*mesh n^3)

theorem free_eq (p : Parameters) (m : Torus n s → ℝ) (x y : Off m) :
    dirichlet p m x.val y.val = freePart p m x y := by
  simp only [dirichlet,pinnedPair,dite_eq_left x.property,dite_eq_left y.property,freePart]

theorem dirichlet_nn (spin : PairInequalities) (p : Parameters) (m : Torus n s → ℝ)
    (x y : Torus n s) : 0 ≤ dirichlet p m x y :=
  pinned_nn spin (fun _ => diagonal p n) m (mul_pos p.positive (pow_pos (mesh_pos n) 3))
    (Cut.bonds_symm n) (Cut.bonds_nonneg n) x y

theorem dirichlet_bound (spin : PairInequalities) (add : AddBonds)
    (p : Parameters) (m : Torus n s → ℝ) (x y : Torus n s) :
    dirichlet p m x y ≤ base p n s x y := by
  by_cases hx : m x = 0
  · by_cases hy : m y = 0
    · rw [free_eq p m ⟨x,hx⟩ ⟨y,hy⟩]
      exact add (Off m) (Torus n s) Subtype.val
        (fun i j => interaction n adj i.val j.val) (interaction n adj) (fun _ => diagonal p n)
        (p.coupling*mesh n^3) Subtype.val_injective (mul_pos p.positive (pow_pos (mesh_pos n) _))
        (fun i j => Cut.bonds_symm n _ _) (Cut.bonds_symm n)
        (fun i j => Cut.bonds_nonneg n _ _) (Cut.bonds_nonneg n) (fun _ _ => le_rfl)
        ⟨x,hx⟩ ⟨y,hy⟩
    · simpa [dirichlet,pinnedPair,hx,hy] using Infrared.S_nn p spin x y
  · simpa [dirichlet,pinnedPair,hx] using Infrared.S_nn p spin x y

theorem pin_cube (add : AddBonds) (p : Parameters) (h : Layer m ρ c D) (x : Torus n s)
    (hr : extent n r ≤ ρ x / 8) :
    cubePair p n r (Geometry.center r) (Geometry.center r) ≤ dirichlet p m x x := by
  let e : Box r → Off m := fun w => ⟨Geometry.chart x w,h.avoids x hr w⟩
  have hi : Function.Injective e := fun _ _ he =>
    chart_inj x (show extent n r ≤ 1/2 by linarith [h.upper x]) (congrArg Subtype.val he)
  have he : (e (Geometry.center r)).val = x := at_center x r
  have ht : cubePair p n r (Geometry.center r) (Geometry.center r) ≤
      freePart p m (e (Geometry.center r)) (e (Geometry.center r)) :=
    add (Box r) (Off m) e (Cut.freeBonds n (Geometry.cube r))
      (fun i j => interaction n adj i.val j.val) (fun _ => diagonal p n) (p.coupling*mesh n^3)
      hi (mul_pos p.positive (pow_pos (mesh_pos _) _))
      (cube_bonds_symm _ _) (fun i j => Cut.bonds_symm _ _ _) (cube_bonds_nn _ _)
      (fun i j => Cut.bonds_nonneg _ _ _) (chart_bonds x) _ _
  rw [← free_eq,he] at ht
  exact ht

theorem pinned_deficit (spin : PairInequalities) (add : AddBonds) (small : SmallCubes p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (s : ℕ) (m ρ : Torus n s → ℝ) (c D : ℝ),
      Layer m ρ c D → ∀ x, green n 0 - dirichlet p m x x ≤ B / ρ x := by
  obtain ⟨δ,K,hδ,hK,hj⟩ := small
  obtain ⟨M,hM,hg⟩ := Free.green_bounds
  let ε := min (1/16 : ℝ) (δ/2)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/16 := min_le_left _ _
  have heδ : ε ≤ δ/2 := min_le_right _ _
  refine ⟨max (M/ε) (K/ε), by positivity, ?_⟩
  filter_upwards [hg] with n hn
  intro s m ρ c D layer x
  have hp := layer.positive x
  have ha := mesh_pos n
  rcases le_total (ε*ρ x) (mesh n) with h|h
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
    rw [le_div_iff₀ hp,le_div_iff₀ he]
    linarith only [hn.2, mul_le_mul_of_nonneg_right h (Free.nonnegative n 0),
      mul_nonneg (dirichlet_nn spin p m x x) (mul_pos he hp).le]
  obtain ⟨r,hmin,hmax⟩ := choose_extent h
  have hr : extent n r ≤ ρ x / 8 := by linarith [mul_le_mul_of_nonneg_right he' hp.le]
  have hsmall : extent n r ≤ δ := by linarith [mul_le_mul_of_nonneg_left (layer.upper x) he.le]
  have hz : Geometry.radius (Geometry.center r).val = 0 := by simp [Geometry.center,Geometry.radius]
  have hh := hj n r hsmall (Geometry.center r) (by rw [hz,Nat.cast_zero,mul_zero]; unfold extent; positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  rw [div_div]
  exact (sub_le_sub_left (pin_cube add p layer x hr) _).trans (hh.trans
    (div_le_div_of_nonneg_left hK (mul_pos he hp) hmin))

/-- The potential in counting-measure units. All terms containing a
pinned evaluation of H vanish. The Laplacian still has all six bonds,
as required by zero extension. -/
def pinnedPotential (p : Parameters) (m : Torus n s → ℝ) :=
  potential (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) (dirichlet p m)

theorem pin_lower (spin : PairInequalities) (add : AddBonds) (hb : PairControl p n s C)
    (m : Torus n s → ℝ) (x : Torus n s) {d : ℝ}
    (hd : green n 0 - dirichlet p m x x ≤ d) :
    mesh n ^ 3 * (1+p.mass - 12*p.coupling*d - 96*p.coupling^2*cubicCost s C) ≤
      pinnedPotential p m x := by
  have hb' (y) : dirichlet p m x y * (distance x y + mesh n) ≤ C :=
    (mul_le_mul_of_nonneg_right (dirichlet_bound spin add p m x y)
      (add_nonneg (Real.sqrt_nonneg _) (mesh_pos n).le)).trans (hb.bound x y)
  have hc := cube_sum x (dirichlet p m x) hb.nn (dirichlet_nn spin p m x)
    hb' (fun y => (dirichlet_bound spin add p m x y).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (hb.difference x y)).2))
  unfold pinnedPotential potential conductance
  rw [Finset.sum_add_distrib, degree, ← Finset.mul_sum]
  exact cancel (mesh_pos n) p.positive le_rfl hd hc

theorem pinned_coarse (spin : PairInequalities) (add : AddBonds)
    (small : SmallCubes p) {s : ℕ} {C c D : ℝ} {m ρ : ∀ n, Torus n s → ℝ} (hc : 0 ≤ C)
    (hg : ∀ᶠ n in atTop, PairControl p n s C)
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ i,
      -(A / ρ n i * mesh n ^ 3) ≤ pinnedPotential p (m n) i := by
  obtain ⟨B,hB,h⟩ := pinned_deficit spin add small
  have hl := p.positive
  refine ⟨coarseCost p s C B, by unfold coarseCost cubicCost; positivity, ?_⟩
  filter_upwards [h,hg,geom] with n hn hg' geom'
  intro i
  have hρ := geom'.positive i
  have ha := mesh_pos n
  refine le_trans ?_ (pin_lower spin add hg' (m n) i (hn s _ _ _ _ geom' i))
  rw [← neg_mul, mul_comm _ (mesh n ^ 3)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ha _).le
  have hz := mul_le_mul_of_nonneg_left (geom'.upper i)
    (show 0 ≤ |1+p.mass| + 96*p.coupling^2*cubicCost s C by unfold cubicCost; positivity)
  have ht := mul_le_mul_of_nonneg_right (neg_le_abs (1+p.mass)) hρ.le
  unfold coarseCost
  field_simp
  linarith only [hz,ht]

/-- Section 4.1, both potentials, with common constant. Geometric layer
bounds are explicit. Neither bound assumes the collar estimate. -/
theorem both_potentials (spin : PairInequalities) (add : AddBonds)
    (dom : GaussianDomination p) (small : SmallCubes p) (dir : DirichletColumns)
    (bump : ChartMoments p) {s : ℕ} {c D : ℝ} {m ρ : ∀ n, Torus n s → ℝ}
    (geom : ∀ᶠ n in atTop, Layer (m n) (ρ n) c D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ i,
      -(A / ρ n i * mesh n ^ 3) ≤ pinnedPotential p (m n) i ∧
      ∀ k : ℝ, 0 ≤ k → -(A / ρ n i * mesh n ^ 3) ≤ torusPotential p (m n) k i := by
  obtain ⟨C,hC,hg⟩ := Infrared.pair_lemma spin add dom small dir bump s
  obtain ⟨A,hA,h1⟩ := pinned_coarse spin add small hC.le hg geom
  obtain ⟨B,hB,h2⟩ := coarse spin add small hC.le hg geom
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [geom,h1,h2] with n hl ha hb
  intro i
  have he (x : ℝ) (hx : x ≤ max A B) :
      -(max A B / ρ n i * mesh n^3) ≤ -(x / ρ n i * mesh n^3) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx (hl.positive i).le)
      (pow_pos (mesh_pos n) 3).le)
  exact ⟨(he _ (le_max_left _ _)).trans (ha i), fun k hk =>
    (he _ (le_max_right _ _)).trans (hb k hk i)⟩

end Surface

end QuarticField
end
