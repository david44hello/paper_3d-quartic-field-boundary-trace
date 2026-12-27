-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.CoverComparison
public import QuarticField.FixedDistance

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace QuarticField.Comparison
open Split Buffered LatticeGibbs.Quartic

variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]

/-- The law on the retained coordinates of a cut Gibbs field has density
given by the fibre integral divided by the full cut partition function. -/
theorem normalized_right_eq {J : I → I → ℝ} (h r l : I → ℝ) (a : ℝ)
    (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)
    {G : (Out A → ℝ) → ℝ} (hg : Measurable G) (hb : ∀ x, |G x| ≤ 1) :
    (∫ φ, G (right A φ) ∂normalized (gibbsMeasure J h r l) (rangeSet I a)) =
      (∫ x in rangeSet (Out A) a, fibre A J h r l a x * G x) / cutZ J h r l a := by
  let H := (rangeSet I a).indicator (G ∘ right A)
  have hm : Measurable H := (hg.comp (right_measurable A)).indicator (range_meas _ _)
  have hu (φ) : |H φ| ≤ 1 := by
    by_cases hx : φ ∈ rangeSet I a
    · simpa only [H, indicator_of_mem hx, Function.comp_apply] using hb (right A φ)
    · simp [H, hx]
  have hi := bounded_weight J h r l hl hm hu
  rw [normalized_integral, ← integral_indicator (range_meas I a),
    integral_gibbsMeasure _ _ _ _ hl, gibbsMean, div_div, fraction _ _ _ _ _ hl,
    mul_comm (partitionFn J h r l)]
  congr 1
  change (∫ φ, weight J h r l φ * H φ) = _
  rw [fubini A _ hi, ← integral_indicator (range_meas (Out A) a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold H
  rw [all_split A]
  by_cases hx : x ∈ rangeSet (Out A) a
  · rw [indicator_of_mem hx, fibre, cutZ, ← integral_mul_const, ← integral_mul_const,
      ← integral_indicator (range_meas _ _)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ rangeSet (In A) a
    · simp [indicator, joint, (projections A u x).1, (projections A u x).2, hu, hx,
        factor_join A J h r l sym, inside]
    · simp [indicator, joint, (projections A u x).1, hu]
  · simp [indicator, joint, (projections A _ x).2, hx]

/-- For two sources agreeing on the retained sites, comparison of the
remaining cut partition functions suffices. Only admissible pairs occur
in the integral, and normalization preserves the factor M. -/
theorem normalized_right_le (p : Parameters) (n : ℕ) {J : I → I → ℝ}
    (h k : I → ℝ) (sym : ∀ i j, J i j = J j i) (he : right A h = right A k)
    {M : ℝ}
    (hc : ∀ x ∈ rangeSet (Out A) (mesh n), ∀ x' ∈ rangeSet (Out A) (mesh n),
      let Z := fun u => localZ A J u (quad p n I) (quartic p n I) (mesh n)
      Z h x * Z k x' ≤ M * (Z k x * Z h x'))
    {G : (Out A → ℝ) → ℝ} (hg : Measurable G) (hb : ∀ x, G x ∈ Icc 0 1) :
    let E := fun u => ∫ φ, G (right A φ) ∂normalized
      (gibbsMeasure J u (quad p n I) (quartic p n I)) (rangeSet I (mesh n))
    E h ≤ M * E k := by
  let r := quad p n I
  let l := quartic p n I
  let a := mesh n
  have hl : ∀ i, 0 < l i := qpos p n
  have pos (u) : 0 < cutZ J u r l a := by
    rw [fraction _ _ _ _ _ hl]
    exact mul_pos (Cut.admitted_pos (mesh_pos n) p.positive (p.bare n) J u Finset.univ)
      (partitionFn_pos _ _ _ _ hl)
  have dec (u) := decomposition A u r l a sym hl
  have bound (x) : |G x| ≤ 1 := (abs_of_nonneg (hb x).1).trans_le (hb x).2
  have ig (u) : IntegrableOn (fun x => fibre A J u r l a x * G x) (rangeSet (Out A) a) := by
    have hi : Integrable (fibre A J u r l a) (volume.restrict (rangeSet (Out A) a)) := (dec u).2
    simpa only [IntegrableOn, mul_comm] using hi.bdd_mul hg.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bound x)
  dsimp only
  rw [normalized_right_eq A h r l a sym hl hg bound, normalized_right_eq A k r l a sym hl hg bound,
    ← mul_div_assoc, div_le_div_iff₀ (pos h) (pos k), mul_assoc M, (dec k).1, (dec h).1]
  refine integrate_pair (range_meas _ _) (ig h) (dec k).2 (ig k) (dec h).2 ?_
  intro x hx x' hx'
  have eq : outside A J h r l = outside A J k r l := by unfold outside; rw [he]
  have hp : 0 ≤ outside A J k r l x * outside A J k r l x' * G x :=
    mul_nonneg (mul_pos (weight_pos _ _ _ _ _) (weight_pos _ _ _ _ _)).le (hb x).1
  have hpair := mul_le_mul_of_nonneg_right (hc x hx x' hx') hp
  unfold fibre
  rw [eq]
  unfold localZ at hpair
  linarith only [hpair]

variable (L : In A → Prop) [DecidablePred L]

/-- The marked spins are the sites of A outside L.
When none couples directly to the exterior, their own weight is the
same for both boundary values. The four remaining partition functions
are compared only on the closed cut cubes. -/
theorem marked_marginal (p : Parameters) (n : ℕ) {J : I → I → ℝ} (h : I → ℝ)
    (sym : ∀ i j, J i j = J j i)
    (hsep : ∀ (i : Out L) (j : Out A), J i.val.val j.val = 0)
    {M : ℝ}
    (hc : ∀ x ∈ rangeSet (Out L) (mesh n), ∀ x' ∈ rangeSet (Out L) (mesh n),
      ∀ y ∈ rangeSet (Out A) (mesh n), ∀ y' ∈ rangeSet (Out A) (mesh n),
      let Z := fun u v => cutZ (Jl L (Jl A J)) (source L (Jl A J) (source A J h v) u)
        (quad p n (In L)) (quartic p n (In L)) (mesh n)
      Z x y * Z x' y' ≤ M * (Z x y' * Z x' y))
    {F : (I → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ φ, F φ ∈ Icc 0 1)
    (ho : ∀ φ ψ, (∀ i : Out L, φ i.val.val = ψ i.val.val) → F φ = F ψ)
    (y : Out A → ℝ) (hy : y ∈ rangeSet (Out A) (mesh n))
    (y' : Out A → ℝ) (hy' : y' ∈ rangeSet (Out A) (mesh n)) :
    let E := Split.conditional A J h (quad p n I) (quartic p n I) (rangeSet (In A) (mesh n)) F
    E y ≤ M * E y' := by
  let G := fun x : Out L → ℝ => F (join A (join L 0 x) 0)
  have hj : Measurable (fun x : Out L → ℝ => join L 0 x) :=
    (split L).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable G :=
    hf.comp ((split A).symm.measurable.comp (hj.prodMk measurable_const))
  have eq (z : Out A → ℝ) (u : In A → ℝ) : F (join A u z) = G (right L u) := by
    apply ho
    intro i
    rw [join_left A u z i.val, join_left A _ _ i.val, join_right L _ _ i]
    rfl
  have he : right L (source A J h y) = right L (source A J h y') := by
    funext i
    simp [right, source, hsep i]
  simp only [Split.conditional, eq]
  exact normalized_right_le L p n (J := Jl A J) (source A J h y) (source A J h y')
    (fun i j => sym i.val j.val) he (M := M)
    (fun x hx x' hx' => hc x hx x' hx' y hy y' hy') hg (fun _ => hb _)

end QuarticField.Comparison
end
