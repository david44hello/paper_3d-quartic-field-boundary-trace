-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinConverse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.Mesh

namespace Deterministic

private def coords (F : ℕ → Field → ℝ) (P : State) : ℕ → ℝ :=
  fun i => expectation P (F i)

private def points (p : Parameters) (F : ℕ → Field → ℝ) (n R : ℕ) : Set (ℕ → ℝ) :=
  (fun η => coords F (pinnedField p n (cube n R) η)) ''
    {η | admissible n (B := cube n R) η}

/-- The restriction A is imposed on each deterministic component before mixing. -/
private def Approx (p : Parameters) (F : ℕ → Field → ℝ) (P : State) (A : Set (ℕ → ℝ)) : Prop :=
  ∃ (n r : ℕ → ℕ) (x : ℕ → ℕ → ℝ), Tendsto n atTop atTop ∧ Tendsto r atTop atTop ∧
    (∀ j, 0 < r j) ∧ (∀ j, x j ∈ convexHull ℝ (points p F (n j) (r j) ∩ A)) ∧
    Tendsto x atTop (𝓝 (coords F P))

/-- Split off the components in a convex bad set. If there are none, the second
endpoint can be chosen arbitrarily in the hull and has weight zero. -/
private theorem split_hull {S B : Set (ℕ → ℝ)} {x : ℕ → ℝ}
    (hB : Convex ℝ B) (hx : x ∈ convexHull ℝ S) (hout : x ∉ B) :
    ∃ (y z : ℕ → ℝ) (t : ℝ), y ∈ convexHull ℝ (S \ B) ∧ z ∈ convexHull ℝ S ∧
      t ∈ Icc (0 : ℝ) 1 ∧ (t < 1 → z ∈ B) ∧ x = t • y + (1 - t) • z := by
  have hgood : (S \ B).Nonempty := by
    by_contra hempty
    exact hout (convexHull_min (fun u hu => by
      by_contra h
      exact hempty ⟨u,hu,h⟩) hB hx)
  by_cases hbad : (S ∩ B).Nonempty
  · have hu : S = (S \ B) ∪ (S ∩ B) := by ext u; simp
    rw [hu, convexHull_union hgood hbad, mem_convexJoin] at hx
    obtain ⟨y,hy,z,hz,a,b,ha,hb,hab,he⟩ := hx
    refine ⟨y,z,a,hy,convexHull_mono inter_subset_left hz,⟨ha,by linarith⟩,
      fun _ => convexHull_min inter_subset_right hB hz, ?_⟩
    rw [show 1 - a = b by linarith]
    exact he.symm
  · have hs : S ⊆ S \ B := fun u hu => ⟨hu,fun hb => hbad ⟨u,hu,hb⟩⟩
    exact ⟨x,x,1,convexHull_mono hs hx,hx,⟨zero_le_one,le_rfl⟩,by simp,by simp⟩

private structure Context (p : Parameters) (K : Specification) (F : ℕ → Field → ℝ)
    (P : State) : Prop where
  inc : ∀ i, IncreasingCylinder (F i)
  determines : ∀ Q R, FieldLaw Q → FieldLaw R → coords F Q = coords F R → Q = R
  tight : MixtureCompact p
  density : UniformDensities p
  common : CommonLaws p K
  extreme : Extreme p K P

variable {p : Parameters} {K : Specification} {P : State} {F : ℕ → Field → ℝ}

/-- Keep the actual finite convex combinations in the converse. Projection
commutes with convex hull, so the same pins and weights extend the chosen
finite vector to all coordinates of the countable family. -/
private theorem approx_step (h : AllIntervals p P) (hF : ∀ i, IncreasingCylinder (F i))
    (j : ℕ) : ∃ (n R : ℕ) (x : ℕ → ℝ), j ≤ n ∧ j < R ∧ x ∈ convexHull ℝ (points p F n R) ∧
      ∀ i ≤ j, |coords F P i - x i| < tol j := by
  let G : Fin (j + 1) → Field → ℝ := fun i => F i.val
  have hg : ∀ i, IncreasingCylinder (G i) := fun i => hF i.val
  obtain ⟨R,hR,hd⟩ := ((eventually_gt_atTop j).and (directions h hg)).exists
  choose C hC using fun i => bounded (hg i)
  let M := ∑ i, |C i|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (n : ℕ) (x) (hx : x ∈ vectors p n R G) : ‖x‖ ≤ M := by
    obtain ⟨η,_,rfl⟩ := hx
    rw [pi_norm_le_iff_of_nonneg hm]
    intro i
    rw [Real.norm_eq_abs]
    have hu := hC i true (pinnedField p n (cube n R) η)
    simp only [value,↓reduceIte] at hu
    exact hu.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨n,hn,y,hy,hdist⟩ := ((eventually_ge_atTop j).and
    (eventual_hull (fun n => vectors p n R G) (fun i => expectation P (G i))
      bound hd (tol j) (tol_pos j))).exists
  let L : (ℕ → ℝ) →ₗ[ℝ] (Fin (j + 1) → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
  have eq : L '' points p F n R = vectors p n R G := by
    rw [points,image_image]
    rfl
  rw [← eq,← L.image_convexHull] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨n,R,x,hn,hR,hx,fun i hi => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (j + 1))).trans_lt hdist

private theorem initial (h : AllIntervals p P) (hF : ∀ i, IncreasingCylinder (F i)) :
    Approx p F P univ := by
  choose n r x hn hr hx he using approx_step h hF
  refine ⟨n,r,x,tendsto_atTop_mono hn tendsto_id,
    tendsto_atTop_mono (fun j => (hr j).le) tendsto_id,
    fun j => (Nat.zero_le _).trans_lt (hr j),fun j => by simpa using hx j,
    tendsto_pi_nhds.mpr ?_⟩
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop i,tol_zero.eventually (gt_mem_nhds hε)] with j hij hj
  rw [Real.dist_eq,abs_sub_comm]
  exact (he j i hij).trans hj

/-- Compactness applies separately to either side of the split. Realizing
the whole vector uses just one pin mixture at each index. -/
private theorem extract (c : Context p K F P) {n r : ℕ → ℕ} {x : ℕ → ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop atTop) (hpos : ∀ j, 0 < r j)
    (hx : ∀ j, x j ∈ convexHull ℝ (points p F (n j) (r j))) :
    ∃ Q, DLR p K Q ∧ ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      Tendsto (x ∘ σ) atTop (𝓝 (coords F Q)) := by
  choose M hm he using fun j =>
    HullMixture.realize_box p (n j) (cube (n j) (r j)) F c.inc (hx j)
  obtain ⟨Q,σ,hσ,hw⟩ := c.tight n r M hn hr hm
  have hb : BoxLimit p Q :=
    ⟨n ∘ σ, fun j => cube (n (σ j)) (r (σ j)), M ∘ σ,
      cube_exhausts (hn.comp hσ.tendsto_atTop) (hr.comp hσ.tendsto_atTop)
        (fun j => hpos (σ j)), fun j => hm (σ j), hw⟩
  refine ⟨Q,hb.dlr c.density c.common,σ,hσ.tendsto_atTop,tendsto_pi_nhds.mpr ?_⟩
  intro i
  exact (hw.cylinder (c.inc i)).congr' (Eventually.of_forall fun j => he (σ j) i)

/-- On the determining family, an affine identity between DLR laws is
already a mixture identity on measures. -/
private theorem pure_left (c : Context p K F P) {Q R : State} (hQ : DLR p K Q)
    (hR : DLR p K R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : coords F P = t • coords F Q + (1 - t) • coords F R) : Q = P := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨S,hs⟩ := Mix.exists_state Q R ht'
  have eq : S = P := by
    apply c.determines S P (hs.field ht' hQ.1.1 hR.1.1) c.extreme.1.1.1
    rw [he]
    funext i
    exact hs.evaluate ht (c.inc i)
  subst S
  exact (c.extreme.2 Q R hQ hR t ht hs).1

/-- Extract the two submixtures and their weight on a common subsequence.
The first weight cannot vanish since the other side is confined to B. -/
private theorem keep_left (c : Context p K F P) {A B : Set (ℕ → ℝ)}
    (hcl : IsClosed B) (hout : coords F P ∉ B)
    {n r : ℕ → ℕ} {y z : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop atTop) (hpos : ∀ j, 0 < r j)
    (hy : ∀ j, y j ∈ convexHull ℝ (points p F (n j) (r j) ∩ A))
    (hz : ∀ j, z j ∈ convexHull ℝ (points p F (n j) (r j)))
    (ht : ∀ j, t j ∈ Icc (0 : ℝ) 1) (hbad : ∀ j, t j < 1 → z j ∈ B)
    (hmix : Tendsto (fun j => t j • y j + (1 - t j) • z j) atTop (𝓝 (coords F P))) :
    Approx p F P A := by
  obtain ⟨Q,hQ,σ,hσ,hq⟩ := extract c (x := y) hn hr hpos
    (fun j => convexHull_mono inter_subset_left (hy j))
  obtain ⟨R,hR,τ,hτ,hr'⟩ := extract c (x := z ∘ σ) (hn.comp hσ) (hr.comp hσ)
    (fun j => hpos (σ j)) (fun j => hz (σ j))
  obtain ⟨a,ha,ρ,hρ,hw⟩ := isCompact_Icc.tendsto_subseq (x := t ∘ σ ∘ τ)
    (fun j => ht (σ (τ j)))
  let φ := σ ∘ τ ∘ ρ
  have hφ : Tendsto φ atTop atTop := hσ.comp (hτ.comp hρ.tendsto_atTop)
  have u : Tendsto (y ∘ φ) atTop (𝓝 (coords F Q)) := hq.comp (hτ.comp hρ.tendsto_atTop)
  have v : Tendsto (z ∘ φ) atTop (𝓝 (coords F R)) := hr'.comp hρ.tendsto_atTop
  have w : Tendsto (t ∘ φ) atTop (𝓝 a) := hw
  have he : coords F P = a • coords F Q + (1 - a) • coords F R :=
    tendsto_nhds_unique (hmix.comp hφ) ((w.smul u).add ((w.const_sub 1).smul v))
  refine ⟨n ∘ φ,r ∘ φ,y ∘ φ,hn.comp hφ,hr.comp hφ,fun j => hpos (φ j),
    fun j => hy (φ j),?_⟩
  rcases ha.2.eq_or_lt with h1 | h1
  · rw [he,h1]
    simpa using u
  have h0 : 0 < a := by
    rcases ha.1.eq_or_lt with h0 | h0
    · have eq : coords F P = coords F R := by simpa [← h0] using he
      exfalso
      apply hout
      rw [eq]
      exact hcl.mem_of_tendsto v ((w.eventually (gt_mem_nhds h1)).mono
        fun j hj => hbad (φ j) hj)
    · exact h0
  rwa [← pure_left c hQ hR ⟨h0,h1⟩ he]

/-- Removing a closed convex set missing the target preserves approximation. -/
private theorem discard (c : Context p K F P) {A B : Set (ℕ → ℝ)}
    (hap : Approx p F P A) (hcl : IsClosed B) (hB : Convex ℝ B)
    (hout : coords F P ∉ B) : Approx p F P (A \ B) := by
  obtain ⟨n,r,x,hn,hr,hpos,hx,hl⟩ := hap
  have ho : ∀ᶠ j in atTop, x j ∉ B := hl.eventually (hcl.isOpen_compl.mem_nhds hout)
  choose σ hge hσ using fun i => ((eventually_ge_atTop i).and ho).exists
  have hs : Tendsto σ atTop atTop := tendsto_atTop_mono hge tendsto_id
  choose y z t hy hz ht hb he using fun j => split_hull hB (hx (σ j)) (hσ j)
  refine keep_left c hcl hout (y := y) (z := z) (hn.comp hs) (hr.comp hs)
    (fun j => hpos (σ j)) ?_ (fun j => convexHull_mono inter_subset_left (hz j))
    ht hb ((hl.comp hs).congr' (Eventually.of_forall he))
  intro j
  rw [← inter_sdiff_assoc]
  exact hy j

/-- Impose finitely many tolerance intervals on every remaining component,
discarding the two closed half-spaces for each coordinate in turn. -/
private theorem restrict_tests (c : Context p K F P) (hap : Approx p F P univ)
    (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, Approx p F P A ∧ ∀ x ∈ A, ∀ i ∈ s, |x i - coords F P i| < ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,hap,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,ha,hs⟩ := ih
    let L : (ℕ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    let a := coords F P i
    have hl := discard c ha (B := {x | x i ≤ a - ε})
      (isClosed_le (continuous_apply i) continuous_const)
      (convex_halfSpace_le L.isLinear _) (show ¬ a ≤ a - ε by linarith)
    have hu := discard c hl (B := {x | a + ε ≤ x i})
      (isClosed_le continuous_const (continuous_apply i))
      (convex_halfSpace_ge L.isLinear _) (show ¬ a + ε ≤ a by linarith)
    refine ⟨_,hu,?_⟩
    rintro x ⟨⟨hx,hlo⟩,hhi⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change ¬ x j ≤ a - ε at hlo
      change ¬ a + ε ≤ x j at hhi
      change |x j - a| < ε
      rw [abs_lt]
      constructor <;> linarith
    · exact hs x hx j hj

/-- A nonempty restricted hull contains an admissible generator. Choose one
on a sufficiently large cube at each stage of the diagonal. -/
private theorem select_pin (c : Context p K F P) (hap : Approx p F P univ) (j : ℕ) :
    ∃ (n R : ℕ) (η : Pins (cube n R)), j ≤ n ∧ j < R ∧ admissible n η ∧
      ∀ i ≤ j, |expectation (pinnedField p n (cube n R) η) (F i) - coords F P i| < tol j := by
  obtain ⟨A,⟨n,r,x,hn,hr,_,hx,_⟩,hs⟩ :=
    restrict_tests c hap (Finset.range (j + 1)) (tol_pos j)
  obtain ⟨k,hk,hk'⟩ := ((hn.eventually (eventually_ge_atTop j)).and
    (hr.eventually (eventually_gt_atTop j))).exists
  obtain ⟨_,⟨η,hη,rfl⟩,ha⟩ := convexHull_nonempty_iff.mp ⟨x k,hx k⟩
  exact ⟨n k,r k,η,hk,hk',hη,fun i hi => hs _ ha i (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hi))⟩

private theorem diagonal (c : Context p K F P) (hap : Approx p F P univ) :
    DeterministicLimit p P := by
  choose n r η hn hr ha he using select_pin c hap
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono (fun j => (hr j).le) tendsto_id
  let M := fun j => pinnedField p (n j) (cube (n j) (r j)) (η j)
  obtain ⟨Q,σ,hσ,hw⟩ := c.tight n r M hn' hr'
    (fun j => deterministic_mixture p _ _ (η j) (ha j))
  have eq : P = Q := by
    apply c.determines P Q c.extreme.1.1.1 hw.1
    funext i
    have hl : Tendsto (fun j => expectation (M j) (F i)) atTop (𝓝 (coords F P i)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [eventually_ge_atTop i,tol_zero.eventually (gt_mem_nhds hε)] with j hij hj
      rw [Real.dist_eq]
      exact (he j i hij).trans hj
    exact tendsto_nhds_unique (hl.comp hσ.tendsto_atTop) (hw.cylinder (c.inc i))
  rw [eq]
  exact ⟨n ∘ σ, fun j => cube (n (σ j)) (r (σ j)), fun j => η (σ j),
    cube_exhausts (hn'.comp hσ.tendsto_atTop) (hr'.comp hσ.tendsto_atTop)
      (fun j => (Nat.zero_le _).trans_lt (hr (σ j))), fun j => ha (σ j), hw⟩

end Deterministic

open Deterministic

/-- Proposition 8.1. Every extreme DLR state is a local weak limit of
growing boxes with a single admissible choice of pins on each box. -/
theorem deterministic {p : Parameters} {K : Specification} {P : State}
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) (tight : MixtureCompact p) (hp : Extreme p K P) :
    DeterministicLimit p P := by
  obtain ⟨F,hF,tests⟩ := OrderTests.test_family
  have hd := uniform_densities spin fixed
  have h : AllIntervals p P := by
    intro R hR D hD g hg M hM G hf hl he
    exact state_envelope spin common hd tight.box.exists_limit hp.1 hR D hD hg hM hf hl he
  refine Deterministic.diagonal (K := K) ⟨hF,?_,tight,hd,common,hp⟩ (initial h hF)
  intro Q R hQ hR eq
  exact Orthants.antisymm hQ hR
    (tests Q R hQ hR fun i => (congrFun eq i).le)
    (tests R Q hR hQ fun i => (congrFun eq i).ge)

end QuarticField.Mesh
end
