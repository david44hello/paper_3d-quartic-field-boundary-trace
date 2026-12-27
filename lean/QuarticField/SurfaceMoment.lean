-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Cubic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Surface
open QuarticField.Geometry Finset
variable {n s : ℕ}

/-- Torus two-point function with quadratic shift k times m.
In the surface application the weights vanish off the layer. -/
def torusPair (p : Parameters) (m : Torus n s → ℝ) (k : ℝ) :=
  penalized (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n^3) m k

def torusPotential (p : Parameters) (m : Torus n s → ℝ) (k : ℝ) :=
  potential (interaction n adj) (fun _ => diagonal p n) (p.coupling * mesh n^3)
    (torusPair p m k)

def weight (ρ : Torus n s → ℝ) (x : Torus n s) :=
  mesh n ^ 3 * (ρ x) ^ (-(3/4 : ℝ))

theorem torus_symm (p : Parameters) (m : Torus n s → ℝ) (k : ℝ) (x y : Torus n s) :
    torusPair p m k x y = torusPair p m k y x := pair_symm _ _ _ _ _

theorem torus_nn (input : Inputs.PairInequalities) (p : Parameters)
    (m : Torus n s → ℝ) (k : ℝ) (x y : Torus n s) :
    0 ≤ torusPair p m k x y :=
  input.positive _ _ _ _ (Cut.bonds_symm n) (Cut.bonds_nonneg n)
    (mul_pos p.positive (pow_pos (mesh_pos n) 3)) x y

theorem weight_one {ρ : Torus n s → ℝ} (x : Torus n s) (h : 0 < ρ x) (h1 : ρ x ≤ 1) :
    mesh n ^ 3 ≤ weight ρ x := by
  rw [weight, Real.rpow_neg h.le]
  exact le_mul_of_one_le_right (pow_pos (mesh_pos _) _).le
    (one_le_inv₀ (Real.rpow_pos_of_pos h _ ) |>.mpr (Real.rpow_le_one h.le h1 (by norm_num)))

theorem improved {v B k ρ a : ℝ} (hc : 0 ≤ B) (hk : 0 ≤ k) (ha : 0 < a)
    (hp : 0 < ρ) (h1 : ρ ≤ 1) (hd : -(B / ρ * a^3) ≤ v)
    (hl : -(B*k*(1+|Real.log ρ|) * a^3) ≤ v) :
    -(4*B*Real.sqrt k * (a^3 * ρ ^ (-(3/4 : ℝ)))) ≤ v ∧
    -(4*B*k ^ (1/3 : ℝ) * (a^3 * ρ ^ (-(3/4 : ℝ)))) ≤ v := by
  have ha3 := pow_pos ha 3
  have hz := interpolate (v := -v / a^3) hc hk hp h1
    ((div_le_iff₀ ha3).mpr (by linarith)) ((div_le_iff₀ ha3).mpr (by linarith))
  constructor
  · linarith only [(div_le_iff₀ ha3).mp hz.1]
  · linarith only [(div_le_iff₀ ha3).mp hz.2]

/-- The distance moment in Lemma 9.2. The only bounds needed from the
earlier sections are the pair majorant, the two potential estimates
before interpolation and the weighted exit estimate. The distance test,
its finite differences, and the estimate of the jump are proved here.
The first conclusion also gives the surface row with leading constant one. -/
theorem torus_moment (skel : Inputs.FirstSkeleton) (spin : Inputs.PairInequalities)
    (p : Parameters) {m ρ : Torus n s → ℝ} {k C B E : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 < ρ i) (h1 : ∀ i, ρ i ≤ 1)
    (hk : 1 ≤ k) (hc : 0 ≤ C) (hb : 0 ≤ B) (he : 0 ≤ E)
    (small : 2 * (4*B*E) ≤ Real.sqrt k)
    (hG : ∀ i j, torusPair p m k i j * (distance i j + mesh n) ≤ C)
    (hd : ∀ i, -(B / ρ i * mesh n ^ 3) ≤ torusPotential p m k i)
    (hl : ∀ i, -(B*k*(1 + |Real.log (ρ i)|) * mesh n ^ 3) ≤ torusPotential p m k i)
    (z : Torus n s)
    (hx : (∑ i, weight ρ i * torusPair p m k i z) ≤ E * row m (torusPair p m k) z) :
    row m (torusPair p m k) z ≤ 1/k + 2*(4*B*E)*Real.sqrt k/k^2 ∧
    k * (∑ i, m i * torusPair p m k z i * distance i z ^ 2) ≤
      2 * (4*B*(3*((side s : ℝ)/2)^2) + (6 + jumpCost s p.coupling C)) * E *
        k ^ (-(2/3 : ℝ)) := by
  let P := torusPair p m k
  let f := fun i => P i z
  let J := conductance (interaction n adj) (p.coupling * mesh n^3) P
  have hsym : ∀ i j, J i j = J j i :=
    conductance_symm _ _ (Cut.bonds_symm n) (torus_symm p m k)
  have hf : ∀ i, 0 ≤ f i := fun i => torus_nn spin p m k i z
  have ha := mesh_pos n
  have hk' := zero_lt_one.trans_le hk
  have hs (i : Torus n s) :
      Barrier.applyOp (torusPotential p m k) J f i + k*m i*f i ≤ if i = z then 1 else 0 :=
    skeleton skel (fun _ => diagonal p n) m k (Cut.bonds_symm n)
      (Cut.bonds_nonneg n) no_loop (mul_pos p.positive (pow_pos ha _)) i z
  have ht (i) := improved hb hk'.le ha (hp i) (h1 i) (hd i) (hl i)
  have hrow : row m P z = ∑ i, m i * f i :=
    sum_congr rfl fun i _ => congrArg (m i * ·) (torus_symm p m k z i)
  rw [hrow] at hx ⊢
  have hχ := row_bound hk' (by positivity : 0 ≤ 4 * B) he small hsym hf hs
    (q := weight ρ) (fun i => (ht i).1) hx
  refine ⟨hχ.2, ?_⟩
  have hw (i) := weight_one i (hp i) (h1 i)
  have hdif (i) : -((6 + jumpCost s p.coupling C) * weight ρ i) ≤
      ∑ j, J i j * (sqDist i z - sqDist j z) := by
    refine (neg_le_neg (mul_le_mul_of_nonneg_left (hw i) ?_)).trans
      (test_operator i z _ _ hc (torus_nn spin p m k i) (hG i))
    unfold jumpCost
    positivity
  have htest := distance_bound hk (by positivity : 0 ≤ 4*B) he
    (show 0 ≤ 6 + jumpCost s p.coupling C by unfold jumpCost; positivity)
    (by positivity : 0 ≤ 3 * ((side s : ℝ) / 2)^2)
    hsym hf hm (fun i => (pow_pos ha _).le.trans (hw i)) hs (fun i => (ht i).2)
    hx hχ.1 (fun i => (sq_distance i z).le) (fun i => sq_bound i z) (sq_self z) hdif
  refine le_trans (le_of_eq ?_) htest
  congr 1
  exact sum_congr rfl fun i _ => by rw [torus_symm p m k z i]

end Surface

end QuarticField
end
