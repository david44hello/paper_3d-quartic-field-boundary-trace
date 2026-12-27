-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inputs.Critical

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Critical
open QuarticField.Geometry Cut Inputs Surface
variable {n s R : ℕ} {p : Parameters} {G : Site → ℝ} {U : ℝ}

def conditioned (p : Parameters) (n s R : ℕ)
    (y : Split.Out (inner (n := n) (s := s) R) → ℝ) :=
  volumeLaw (bonds n s R) (field n s R y) (mesh n) p.coupling (bareCritical p n)

def zeroPair (p : Parameters) (n s R : ℕ) (i j : Core n s R) :=
  ∫ φ, φ i * φ j ∂volumeLaw (bonds n s R) 0 (mesh n) p.coupling (bareCritical p n)

theorem bonds_sym (n s R : ℕ) (i j : Core n s R) : bonds n s R i j = bonds n s R j i :=
  Cut.bonds_symm n _ _

theorem bonds_nn (n s R : ℕ) (i j : Core n s R) : 0 ≤ bonds n s R i j :=
  Cut.bonds_nonneg n _ _

theorem recenter_self (i : Core n s R) : recenter i i = 0 := sub_self _

theorem covers (i : Core n s R) :
    ∀ᶠ d in atTop, ∀ u, recenter i u ∈ Geometry.cube d := by
  apply eventually_all.mpr
  intro u
  filter_upwards [eventually_ge_atTop (radius (recenter i u))] with d hd
  exact (Geometry.mem_cube _ _).mpr hd

theorem pair_le (add : AddBonds) (hs : 8*R ≤ side s)
    (hg : ∀ z, Tendsto (fun d => atPair p n d z) atTop (𝓝 (G z)))
    (i j : Core n s R) :
    zeroPair p n s R i j ≤ G (recenter i j) := by
  refine ge_of_tendsto (hg _) ?_
  filter_upwards [covers i] with d hd
  let e : Core n s R → Box d := fun u => ⟨recenter i u, hd u⟩
  have hinj : Function.Injective e :=
    fun _ _ he => recenter_inj i (congrArg Subtype.val he)
  have h0 : e i = Geometry.center d := Subtype.ext (recenter_self i)
  have ht := add (Core n s R) (Box d) e (bonds n s R) (freeBonds n (Geometry.cube d))
    (fun _ => 6*mesh n + mesh n^3*bareCritical p n) (p.coupling * mesh n^3) hinj
    (mul_pos p.positive (pow_pos (mesh_pos n) _)) (bonds_sym _ _ _) (cube_bonds_symm n d)
    (bonds_nn _ _ _) (cube_bonds_nn n d) (recenter_bonds hs i) i j
  rw [h0] at ht
  rw [atPair, dite_eq_left (hd j)]
  exact ht

theorem field_positive (n q : ℕ) : 0 ≤ distantField n q := by
  intro i
  rw [Pi.zero_apply, distantField]
  split
  · have := mesh_pos n
    unfold threshold
    positivity
  · exact le_rfl

theorem compare_mean (add : EnlargeMean) (hs : 8*R ≤ side s) {q : ℕ}
    (hu : Tendsto (fun d => atOrigin p n d (distantField n q)) atTop (𝓝 U))
    (i : Core n s R) (f : Core n s R → ℝ) (hn : 0 ≤ f)
    (hf : ∀ j, f j ≤ distantField n q (recenter i j)) :
    spinMean (volumeLaw (bonds n s R) f (mesh n) p.coupling (bareCritical p n)) i ≤ U := by
  refine ge_of_tendsto hu ?_
  filter_upwards [covers i] with d hd
  let e : Core n s R → Box d := fun u => ⟨recenter i u, hd u⟩
  have hinj : Function.Injective e :=
    fun _ _ he => recenter_inj i (congrArg Subtype.val he)
  have h0 : e i = Geometry.center d := Subtype.ext (recenter_self i)
  have ht := add (Core n s R) (Box d) e (bonds n s R) (freeBonds n (Geometry.cube d))
    f (fun v => distantField n q v.val) (mesh n) p.coupling (bareCritical p n)
    hinj (mesh_pos _) p.positive (bonds_sym _ _ _) (cube_bonds_symm n d)
    (bonds_nn _ _ _) (cube_bonds_nn n d) (recenter_bonds hs i) hn
    (fun j => field_positive n q j.val) hf i
  rw [h0] at ht
  exact ht

theorem good_mean (spin : SpinInequalities) (add : EnlargeMean)
    (hR : 8 ≤ R) (hs : 8*R ≤ side s)
    (hu : Tendsto (fun d => atOrigin p n d (distantField n (R/4))) atTop (𝓝 U))
    {y} (hy : y ∈ good n s R) (w : Box (half n R)) :
    |spinMean (conditioned p n s R y) (sample n s R (by omega) hs w)| ≤ U := by
  let i := sample n s R (by omega) hs w
  let f := field n s R y
  let a := mesh n
  let J := bonds n s R
  let b := bareCritical p n
  have ha := mesh_pos n
  have hb : ∀ j, |f j| ≤ distantField n (R/4) (recenter i j) := by
    intro j
    by_cases hz : f j = 0
    · rw [hz,abs_zero]; exact field_positive _ _ _
    have hq : ((R/4 : ℕ):ℝ) ≤ (R:ℝ)/4 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      exact_mod_cast Nat.div_mul_le_self R 4
    rw [distantField, ite_eq_left (hq.trans (distant hR hs w j hz))]
    have hn : 0 ≤ threshold (mesh n) := (Real.rpow_pos_of_pos ha _).le
    exact (field_bound hs hy j).trans (by linarith only [mul_nonneg ha.le hn])
  have he := compare_mean add hs hu i (fun j => |f j|) (fun _ => abs_nonneg _) hb
  have co := spin.finite _ J a p.coupling b ha p.positive (bonds_sym _ _ _) (bonds_nn _ _ _)
  change |spinMean (volumeLaw J f a p.coupling b) i| ≤ U
  rw [abs_le, neg_le]
  refine ⟨?_, (co.association f (fun j => |f j|) (fun _ => le_abs_self _) i).trans he⟩
  rw [← flip_mean J f b ha p.positive i]
  exact (co.association (-f) (fun j => |f j|) (fun _ => neg_le_abs _) i).trans he

end Critical

end QuarticField
end
