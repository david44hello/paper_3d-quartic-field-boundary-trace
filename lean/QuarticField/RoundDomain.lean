-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FrontierNull

/-!
# Bounded completion of a regular open set

The main theorem is `QuarticField.RoundDomain.exists_domain`. We glue
local defining functions with smooth cutoffs on a large compact set.
At a common zero their directional derivatives have compatible signs.
For fixed radius, centers of tangent spheres belong to the two normal
images of a subset of the frontier. Both images have dimension at most
two. A small translation thus gives a transverse sphere. Integrating a
smooth transition rounds the intersection while preserving the inner ball.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Classical Topology ContDiff
namespace QuarticField.RoundDomain

/-- A primitive of a transition from slope zero to slope one on [0, ε]. -/
def primitive (ε x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.smoothTransition (t / ε)

/-- Horizontal shift that makes the slope-one end agree with the identity. -/
def offset (ε : ℝ) : ℝ := ε - primitive ε ε

def smoothMax (ε a b : ℝ) : ℝ := b + primitive ε (a - b + offset ε)

def blend (ε a b : ℝ) : ℝ := Real.smoothTransition ((a - b + offset ε) / ε)

variable {ε a b : ℝ}

theorem transition_continuous (ε : ℝ) :
    Continuous (fun t : ℝ => Real.smoothTransition (t / ε)) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const ε)

theorem primitive_deriv (ε x : ℝ) :
    HasDerivAt (primitive ε) (Real.smoothTransition (x / ε)) x := by
  have hc := transition_continuous ε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_smooth (ε : ℝ) : ContDiff ℝ ∞ (primitive ε) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (primitive_deriv ε x).differentiableAt, ?_⟩
  rw [show deriv (primitive ε) = fun x => Real.smoothTransition (x / ε) from
    funext fun x => (primitive_deriv ε x).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

theorem primitive_mono (ε : ℝ) : Monotone (primitive ε) :=
  monotone_of_hasDerivAt_nonneg (f' := fun x => Real.smoothTransition (x / ε))
    (primitive_deriv ε) (fun _ => Real.smoothTransition.nonneg _)

theorem gap_mono (ε : ℝ) : Monotone (fun t => t - primitive ε t) :=
  monotone_of_hasDerivAt_nonneg (f' := fun x => 1 - Real.smoothTransition (x / ε))
    (fun x => (hasDerivAt_id' x).fun_sub (primitive_deriv ε x))
    (fun _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))

theorem primitive_zero (he : 0 < ε) (ha : a ≤ 0) : primitive ε a = 0 := by
  unfold primitive
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  intro t ht
  rw [uIcc_of_ge ha] at ht
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 he.le)

theorem primitive_linear (he : 0 < ε) (ha : ε ≤ a) : primitive ε a = a - offset ε := by
  have hc := transition_continuous ε
  have hu : (∫ t in ε..a, Real.smoothTransition (t / ε)) = a - ε := by
    refine (intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_).trans ?_
    · intro t ht
      rw [uIcc_of_le ha] at ht
      exact Real.smoothTransition.one_of_one_le ((one_le_div he).mpr ht.1)
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε a)
  rw [hu] at h
  unfold offset primitive
  linarith

theorem offset_mem (he : 0 < ε) : offset ε ∈ Icc 0 ε := by
  have h₀ := primitive_zero he (le_refl (0 : ℝ))
  have h₁ := primitive_mono ε he.le
  have h₂ : 0 - primitive ε 0 ≤ ε - primitive ε ε := gap_mono ε he.le
  unfold offset
  constructor <;> linarith

theorem smoothMax_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => smoothMax ε x.1 x.2) :=
  contDiff_snd.add ((primitive_smooth ε).comp ((contDiff_fst.sub contDiff_snd).add contDiff_const))

theorem blend_mem (ε a b : ℝ) : blend ε a b ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem left_branch (he : 0 < ε) (h : ε ≤ a - b) :
    smoothMax ε a b = a ∧ blend ε a b = 1 := by
  have ht : ε ≤ a - b + offset ε := h.trans (le_add_of_nonneg_right (offset_mem he).1)
  constructor
  · rw [smoothMax, primitive_linear he ht]
    ring
  · exact Real.smoothTransition.one_of_one_le ((one_le_div he).mpr ht)

theorem right_branch (he : 0 < ε) (h : a - b ≤ -ε) :
    smoothMax ε a b = b ∧ blend ε a b = 0 := by
  have ht : a - b + offset ε ≤ 0 := by linarith [(offset_mem he).2]
  constructor
  · rw [smoothMax, primitive_zero he ht, add_zero]
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht he.le)

/-- The regularized maximum dominates both arguments. -/
theorem max_le_smoothMax (he : 0 < ε) (a b : ℝ) : max a b ≤ smoothMax ε a b := by
  set t := a - b + offset ε
  apply max_le
  · change a ≤ b + primitive ε t
    rcases le_total ε t with ht|ht
    · rw [primitive_linear he ht]
      unfold t
      linarith
    · have hx : t - primitive ε t ≤ ε - primitive ε ε := gap_mono ε ht
      unfold t offset at *
      linarith
  · change b ≤ b + primitive ε t
    apply le_add_of_nonneg_right
    rcases le_total t 0 with ht|ht
    · exact (primitive_zero he ht).symm.le
    · exact (primitive_zero he le_rfl).symm.le.trans (primitive_mono ε ht)

/-- In the blending region the excess over the second input is at most ε. -/
theorem smoothMax_upper (he : 0 < ε) (h : a - b ≤ ε) : smoothMax ε a b ≤ b + ε := by
  have h₁ := (left_branch (a := ε) (b := 0) he (by linarith)).1
  rw [smoothMax, zero_add, sub_zero] at h₁
  exact add_le_add le_rfl ((primitive_mono ε (add_le_add h le_rfl)).trans_eq h₁)

theorem smoothMax_neg_iff (he : 0 < ε) (hb : b < -ε) :
    smoothMax ε a b < 0 ↔ a < 0 := by
  refine ⟨fun h => lt_of_le_of_lt ((le_max_left _ _).trans (max_le_smoothMax he a b)) h,
    fun ha => ?_⟩
  rcases le_total ε (a - b) with h|h
  · rwa [(left_branch he h).1]
  · exact (smoothMax_upper he h).trans_lt (by linarith)

theorem near_corner (he : 0 < ε) (h : smoothMax ε a b = 0)
    (h₁ : -ε ≤ a - b) (h₂ : a - b ≤ ε) : |a| + |b| ≤ 3 * ε := by
  have hm := max_le_smoothMax he a b
  rw [h, max_le_iff] at hm
  rw [abs_of_nonpos hm.1, abs_of_nonpos hm.2]
  linarith [smoothMax_upper he h₂]

/-- The cut is the negative sublevel set of this C² defining function. -/
def rounded (ε : ℝ) (g q : Space → ℝ) (x : Space) : ℝ :=
  smoothMax ε (g x) (q x)

variable {W K : Set Space} {g q : Space → ℝ}

theorem rounded_smooth (hg : ContDiffOn ℝ 2 g W) (hq : ContDiffOn ℝ 2 q W) (ε : ℝ) :
    ContDiffOn ℝ 2 (rounded ε g q) W :=
  ((smoothMax_smooth ε).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).comp_contDiffOn
    (hg.prodMk hq)

/-- The derivative of the rounded maximum is a convex combination of the
two original derivatives, including at both ends of the transition. -/
theorem rounded_fderiv {x : Space} (hg : DifferentiableAt ℝ g x)
    (hq : DifferentiableAt ℝ q x) (ε : ℝ) :
    fderiv ℝ (rounded ε g q) x =
      blend ε (g x) (q x) • fderiv ℝ g x + (1 - blend ε (g x) (q x)) • fderiv ℝ q x := by
  have h := (hg.hasFDerivAt.fun_sub hq.hasFDerivAt).add_const (offset ε)
  have hp := (primitive_deriv ε (g x - q x + offset ε)).comp_hasFDerivAt x h
  refine (hq.hasFDerivAt.fun_add hp).fderiv.trans ?_
  ext v
  let t := blend ε (g x) (q x)
  change fderiv ℝ q x v + t * (fderiv ℝ g x v - fderiv ℝ q x v) =
    t * fderiv ℝ g x v + (1-t) * fderiv ℝ q x v
  ring

/-- The compact set of potential corners is tested against every convex
coefficient. Vanishing would require both defining functions to vanish
and a nontrivial dependence of their derivatives. -/
theorem uniform_corner (hK : IsCompact K) (ho : IsOpen W) (hw : K ⊆ W)
    (hg : ContDiffOn ℝ 2 g W) (hq : ContDiffOn ℝ 2 q W)
    (ht : ∀ x ∈ K, g x = 0 → q x = 0 →
      LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ q x]) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, |g x| + |q x| < η →
      t • fderiv ℝ g x + (1-t) • fderiv ℝ q x ≠ 0 := by
  let A := K ×ˢ Icc (0 : ℝ) 1
  let F : Space × ℝ → ℝ := fun z => |g z.1| + |q z.1| +
    ‖z.2 • fderiv ℝ g z.1 + (1-z.2) • fderiv ℝ q z.1‖
  have maps : MapsTo (Prod.fst : Space × ℝ → Space) A W := fun _ hz => hw hz.1
  have hc (f : Space → ℝ) (hf : ContDiffOn ℝ 2 f W) :
      ContinuousOn (fun z : Space × ℝ => fderiv ℝ f z.1) A :=
    ((hf.fderiv_of_isOpen ho (m := 1) (by norm_num)).continuousOn).comp
      continuous_fst.continuousOn maps
  have hF : ContinuousOn F A :=
    (((hg.continuousOn.comp continuous_fst.continuousOn maps).abs).add
      (hq.continuousOn.comp continuous_fst.continuousOn maps).abs).add
        (((continuous_snd.continuousOn.smul (hc g hg)).add
          ((continuousOn_const.sub continuous_snd.continuousOn).smul (hc q hq))).norm)
  have hp (z : Space × ℝ) (hz : z ∈ A) : 0 < F z := by
    unfold F
    by_cases h₁ : g z.1 = 0
    · by_cases h₂ : q z.1 = 0
      · have hn : z.2 • fderiv ℝ g z.1 + (1-z.2) • fderiv ℝ q z.1 ≠ 0 := by
          intro he
          obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp (ht z.1 hz.1 h₁ h₂) _ _ he
          linarith
        exact add_pos_of_nonneg_of_pos (by positivity) (norm_pos_iff.mpr hn)
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h₂)) (norm_nonneg _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (abs_pos.mpr h₁) (abs_nonneg _)) (norm_nonneg _)
  obtain ⟨η,hη,hle⟩ := (hK.prod isCompact_Icc).exists_forall_le' hF hp
  refine ⟨η,hη,fun x hx t ht' hlt hzero => ?_⟩
  have h := hle (x,t) ⟨hx,ht'⟩
  simp only [F,hzero,norm_zero,add_zero] at h
  exact hlt.not_ge h

/-- For all sufficiently small smoothing widths the entire zero level is
regular on the compact set. Away from the corner the function is exact. -/
theorem regular_level (hK : IsCompact K) (ho : IsOpen W) (hw : K ⊆ W)
    (hg : ContDiffOn ℝ 2 g W) (hq : ContDiffOn ℝ 2 q W)
    (hgr : ∀ x ∈ K, g x = 0 → fderiv ℝ g x ≠ 0)
    (hqr : ∀ x ∈ K, q x = 0 → fderiv ℝ q x ≠ 0)
    (ht : ∀ x ∈ K, g x = 0 → q x = 0 →
      LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ q x]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ K,
      rounded ε g q x = 0 → fderiv ℝ (rounded ε g q) x ≠ 0 := by
  obtain ⟨η,hη,hcorner⟩ := uniform_corner hK ho hw hg hq ht
  refine ⟨η / 3,by positivity,fun ε he hδ x hx hz => ?_⟩
  have hn := ho.mem_nhds (hw hx)
  rw [rounded_fderiv ((hg.contDiffAt hn).differentiableAt two_ne_zero)
    ((hq.contDiffAt hn).differentiableAt two_ne_zero)]
  unfold rounded at hz
  rcases le_total ε (g x - q x) with h|h
  · obtain ⟨hl,hb⟩ := left_branch he h
    rw [hb, one_smul, sub_self, zero_smul, add_zero]
    exact hgr x hx (hl.symm.trans hz)
  rcases le_total (g x - q x) (-ε) with h'|h'
  · obtain ⟨hr,hb⟩ := right_branch he h'
    rw [hb, zero_smul, sub_zero, one_smul, zero_add]
    exact hqr x hx (hr.symm.trans hz)
  exact hcorner x hx _ (blend_mem _ _ _) ((near_corner he hz h' h).trans_lt (by linarith))

variable {D U : Set Space}

/-- Generic rounding inside a compact set. The second defining function
is negative only inside K, and on U it is separated from zero. -/
theorem round_cut (hK : IsCompact K) (ho : IsOpen W) (hw : K ⊆ W)
    (hg : ContDiffOn ℝ 2 g W) (hq : ContDiffOn ℝ 2 q W)
    (hD : ∀ x ∈ W, x ∈ D ↔ g x < 0)
    (hc : ∀ x, q x < 0 → x ∈ K)
    (hgr : ∀ x ∈ K, g x = 0 → fderiv ℝ g x ≠ 0)
    (hqr : ∀ x ∈ K, q x = 0 → fderiv ℝ q x ≠ 0)
    (ht : ∀ x ∈ K, g x = 0 → q x = 0 →
      LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ q x])
    {ρ : ℝ} (hr : 0 < ρ) (hu : ∀ x ∈ U, q x ≤ -ρ) :
    ∃ E : Domain, E.val ⊆ D ∧ closure E.val ⊆ K ∧ E.val ∩ U = D ∩ U := by
  obtain ⟨δ,hδ,hreg⟩ := regular_level hK ho hw hg hq hgr hqr ht
  let ε := min δ ρ / 2
  have he : 0 < ε := half_pos (lt_min hδ hr)
  have he₁ : ε < δ := (half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
  have he₂ : ε < ρ := (half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  let F := rounded ε g q
  let E := {x | F x < 0}
  have hF : ContDiffOn ℝ 2 F W := rounded_smooth hg hq ε
  have neg (x) (hx : x ∈ E) : g x < 0 ∧ q x < 0 :=
    max_lt_iff.mp ((max_le_smoothMax he (g x) (q x)).trans_lt hx)
  have sub : E ⊆ K := fun x hx => hc x (neg x hx).2
  have cls : closure E ⊆ K := closure_minimal sub hK.isClosed
  have op : IsOpen E :=
    hF.continuousOn.isOpen_preimage (t := Iio 0) ho (sub.trans hw) isOpen_Iio
  have regular : Regular E := by
    refine ⟨op, fun x hx => ?_⟩
    have hxK := cls (frontier_subset_closure hx)
    have hxW : x ∈ W := hw hxK
    have hz : F x = 0 := SurfaceGrowth.zero_on_frontier op hF.continuousOn
      (fun _ _ => Iff.rfl) (ho.interior_eq.symm ▸ hxW) hx
    exact ⟨F,W,ho.mem_nhds hxW,hF,hz,hreg ε he he₁ x hxK hz,fun _ _ => Iff.rfl⟩
  have hsub : E ⊆ D := fun x hx => (hD x (hw (sub hx))).mpr (neg x hx).1
  refine ⟨⟨E,regular,hK.isBounded.subset sub⟩,hsub,cls,Subset.antisymm
    (inter_subset_inter hsub Subset.rfl) ?_⟩
  rintro x ⟨hxD,hxU⟩
  have hxq : q x < -ε := (hu x hxU).trans_lt (neg_lt_neg he₂)
  have hxW := hw (hc x (hxq.trans (neg_neg_of_pos he)))
  exact ⟨(smoothMax_neg_iff he hxq).mpr ((hD x hxW).mp hxD), hxU⟩

variable {T R : ℝ}

/-- The Euclidean sphere, in the product-norm coordinates of the field. -/
def sphereLevel (T : ℝ) (x : Space) : ℝ := (∑ i, (x i)^2) - T^2

theorem sphere_smooth (T : ℝ) : ContDiff ℝ 2 (sphereLevel T) := by
  unfold sphereLevel
  fun_prop

theorem sphere_inside (hT : 0 < T) (x : Space) (hx : sphereLevel T x < 0) :
    x ∈ Metric.closedBall (0 : Space) T := by
  apply Metric.mem_closedBall.mpr
  refine (dist_pi_le_iff hT.le).mpr fun i => ?_
  have hi : (x i)^2 ≤ ∑ j, (x j)^2 :=
    Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  unfold sphereLevel at hx
  nlinarith [sq_abs (x i)]

theorem sphere_regular (hT : 0 < T) (x : Space) (hx : sphereLevel T x = 0) :
    fderiv ℝ (sphereLevel T) x ≠ 0 := by
  have h : (sphereLevel T) ∘ (fun t : ℝ => t • x) =
      fun t : ℝ => t^2 * T^2 - T^2 := by
    funext t
    have hsum : (∑ i, (x i)^2) = T^2 := sub_eq_zero.mp hx
    simp only [Function.comp_apply, sphereLevel, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, hsum]
  have hd := ((sphere_smooth T).differentiable two_ne_zero
    ((fun t : ℝ => t • x) 1)).hasFDerivAt.comp_hasDerivAt 1
      ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  rw [h] at hd
  have eq := hd.unique (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (T^2)).sub_const (T^2))
  intro hn
  simp [hn, hT.ne'] at eq

theorem sphere_margin (hR : 0 < R) (hT : 2*R < T) :
    0 < T^2 - 3*R^2 ∧ ∀ x ∈ Metric.ball (0 : Space) R, sphereLevel T x ≤ -(T^2 - 3*R^2) := by
  refine ⟨by nlinarith,fun x hx => ?_⟩
  have hsub (i : Fin 3) : (x i)^2 ≤ R^2 := by
    have hi := (dist_le_pi_dist x (0 : Space) i).trans (Metric.mem_ball.mp hx).le
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at hi
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hi 2)
  have hs : (∑ i, (x i)^2) ≤ ∑ _ : Fin 3, R^2 :=
    Finset.sum_le_sum fun i _ => hsub i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  unfold sphereLevel
  linarith

/-- A concrete transverse sphere can be rounded inside the given open
chart. The resulting domain is contained in D. -/
theorem round_sphere (hR : 0 < R) (hT : 2*R < T)
    (ho : IsOpen W) (hw : Metric.closedBall (0 : Space) T ⊆ W)
    (hg : ContDiffOn ℝ 2 g W) (hD : ∀ x ∈ W, x ∈ D ↔ g x < 0)
    (hgr : ∀ x ∈ W, g x = 0 → fderiv ℝ g x ≠ 0)
    (ht : ∀ x ∈ W, g x = 0 → sphereLevel T x = 0 →
      LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ (sphereLevel T) x]) :
    ∃ E : Domain, E.val ⊆ D ∧ closure E.val ⊆ Metric.closedBall (0 : Space) T ∧
      E.val ∩ Metric.ball 0 R = D ∩ Metric.ball 0 R := by
  have hpos : 0 < T := by linarith
  obtain ⟨hr,hu⟩ := sphere_margin hR hT
  exact round_cut (isCompact_closedBall _ _) ho hw hg (sphere_smooth T).contDiffOn hD
    (sphere_inside hpos) (fun x hx => hgr x (hw hx)) (fun x _ => sphere_regular hpos x)
    (fun x hx => ht x (hw hx)) hr hu

/-- A weak sign condition is preserved when a local defining function
is multiplied by a nonnegative cutoff and extended by zero. -/
def WeakSign (D : Set Space) (g : Space → ℝ) : Prop :=
  ∀ x, (x ∈ D → g x ≤ 0) ∧ (x ∉ D → 0 ≤ g x)

def DefinesAt (D : Set Space) (g : Space → ℝ) (x : Space) : Prop :=
  (x ∈ D ↔ g x < 0) ∧ (g x = 0 → fderiv ℝ g x ≠ 0)

theorem WeakSign.add (hg : WeakSign D g) (hq : WeakSign D q) : WeakSign D (g + q) :=
  fun x => ⟨fun hx => add_nonpos ((hg x).1 hx) ((hq x).1 hx),
    fun hx => add_nonneg ((hg x).2 hx) ((hq x).2 hx)⟩

theorem directional_limit {x : Space} (hg : DifferentiableAt ℝ g x) (hz : g x = 0)
    (v : Space) : Tendsto (fun t : ℝ => t⁻¹ * g (x + t • v)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g x v)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hbase : DifferentiableAt ℝ g ((fun t : ℝ => x + t • v) 0) := by simpa using hg
  have h := (hbase.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  simpa [Function.comp_def,hz,smul_eq_mul] using h

/-- At a common zero, the two signed functions have directional derivatives
of the same weak sign along every line. Thus there is no cancellation. -/
theorem sum_regular {x : Space} (hg : DifferentiableAt ℝ g x) (hq : DifferentiableAt ℝ q x)
    (hs : WeakSign D g) (ht : WeakSign D q) (h₁ : g x = 0) (h₂ : q x = 0)
    (hne : fderiv ℝ g x ≠ 0) : fderiv ℝ (g + q) x ≠ 0 := by
  have hprod (y) : 0 ≤ g y * q y := by
    by_cases hy : y ∈ D
    · exact mul_nonneg_of_nonpos_of_nonpos ((hs y).1 hy) ((ht y).1 hy)
    · exact mul_nonneg ((hs y).2 hy) ((ht y).2 hy)
  intro hzero
  apply hne
  ext v
  have hl := (directional_limit hg h₁ v).mul (directional_limit hq h₂ v)
  have h : 0 ≤ fderiv ℝ g x v * fderiv ℝ q x v := by
    refine ge_of_tendsto hl (Eventually.of_forall fun t => ?_)
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (hprod _)
  rw [(hg.hasFDerivAt.add hq.hasFDerivAt).fderiv] at hzero
  have he : fderiv ℝ g x v + fderiv ℝ q x v = 0 :=
    congrArg (fun L : Space →L[ℝ] ℝ => L v) hzero
  change fderiv ℝ g x v = 0
  rw [show fderiv ℝ q x v = -(fderiv ℝ g x v) by linarith] at h
  nlinarith [sq_nonneg (fderiv ℝ g x v)]

theorem DefinesAt.add {x : Space} (hd : DefinesAt D g x)
    (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q)
    (hs : WeakSign D g) (ht : WeakSign D q) : DefinesAt D (g + q) x := by
  refine ⟨⟨fun h => add_neg_of_neg_of_nonpos (hd.1.mp h) ((ht x).1 h), fun h => ?_⟩,?_⟩
  · by_contra hn
    exact (not_lt_of_ge (((hs.add ht) x).2 hn)) h
  · intro h
    rw [Pi.add_apply] at h
    have he : g x = 0 := by
      by_cases hx : x ∈ D
      · linarith [(hs x).1 hx, (ht x).1 hx]
      · linarith [(hs x).2 hx, (ht x).2 hx]
    exact sum_regular (hg.differentiable two_ne_zero x) (hq.differentiable two_ne_zero x)
      hs ht he (by linarith) (hd.2 he)

/-- Extend the charts furnished by regularity with constant charts away
from the frontier. A chart may be shrunk to keep the derivative nonzero. -/
theorem local_defining (hD : Regular D) (x : Space) :
    ∃ (g : Space → ℝ) (W : Set Space), IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 2 g W ∧
      ∀ y ∈ W, DefinesAt D g y := by
  by_cases hx : x ∈ D
  · refine ⟨fun _ => -1,D,hD.1,hx,contDiffOn_const,fun y hy => ?_⟩
    simp [DefinesAt,hy]
  by_cases hc : x ∈ closure D
  · have hx' : x ∈ frontier D := by rw [hD.1.frontier_eq]; exact ⟨hc,hx⟩
    obtain ⟨g,U,hu,hg,_,hne,hside⟩ := hD.2 x hx'
    have hn : {y | fderiv ℝ g y ≠ 0} ∈ 𝓝 x :=
      ((hg.contDiffAt hu).continuousAt_fderiv two_ne_zero).preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hne)
    obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp (inter_mem hu hn)
    refine ⟨g,W,ho,hxw,hg.mono (hw.trans inter_subset_left), fun y hy => ?_⟩
    exact ⟨hside y (hw hy).1, fun _ => (hw hy).2⟩
  refine ⟨fun _ => 1,(closure D)ᶜ,isClosed_closure.isOpen_compl,hc,
    contDiffOn_const,fun y hy => ?_⟩
  have hn : y ∉ D := fun h => hy (subset_closure h)
  simp [DefinesAt,hn]

/-- A smooth cutoff keeps a chart unchanged on a smaller ball and
gives a globally defined C² function of the right weak sign. -/
theorem cutoff_chart (hD : Regular D) (x : Space) :
    ∃ V ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiff ℝ 2 g ∧ WeakSign D g ∧
      ∀ y ∈ V, DefinesAt D g y := by
  obtain ⟨g,W,ho,hx,hg,hd⟩ := local_defining hD x
  obtain ⟨r,hr,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2,r,half_pos hr,half_lt_self hr⟩
  let F := fun y => χ y * g y
  have hz (y : Space) (hy : y ∉ Metric.closedBall x r) : F y = 0 := by
    have h : χ.rOut ≤ dist y x := (not_le.mp (mt Metric.mem_closedBall.mpr hy)).le
    rw [show F y = χ y * g y from rfl, χ.zero_of_le_dist h, zero_mul]
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · have hχ : ContDiff ℝ 2 (χ : Space → ℝ) := χ.contDiff
      exact hχ.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds (hw hy)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z h
      exact hz z h
  have hs : WeakSign D F := by
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · have he := (hd y (hw hy)).1
      exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos χ.nonneg (he.mp h).le,
        fun h => mul_nonneg χ.nonneg (not_lt.mp fun hh => h (he.mpr hh))⟩
    · simp [hz y hy]
  refine ⟨Metric.ball x (r/2), Metric.ball_mem_nhds x (half_pos hr), F,hF,hs,?_⟩
  intro y hy
  have hyW := hw (Metric.ball_subset_closedBall (Metric.ball_subset_ball
    (half_lt_self hr).le hy))
  have eq : F =ᶠ[𝓝 y] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz'
    change χ z * g z = g z
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz'), one_mul]
  unfold DefinesAt
  rw [eq.eq_of_nhds, eq.fderiv_eq]
  exact hd y hyW

/-- A finite sum of local charts provides one regular defining function
on any prescribed compact set. -/
theorem defining_on_compact (hD : Regular D) (hK : IsCompact K) :
    ∃ g : Space → ℝ, ContDiff ℝ 2 g ∧ WeakSign D g ∧ ∀ x ∈ K, DefinesAt D g x := by
  refine hK.induction_on (p := fun S => ∃ g : Space → ℝ,
    ContDiff ℝ 2 g ∧ WeakSign D g ∧ ∀ x ∈ S, DefinesAt D g x) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0,contDiff_const,fun _ => ⟨fun _ => le_rfl,fun _ => le_rfl⟩,
      fun x hx => (notMem_empty x hx).elim⟩
  · rintro S T hst ⟨g,hg,hs,hd⟩
    exact ⟨g,hg,hs,fun x hx => hd x (hst hx)⟩
  · rintro S T ⟨g,hg,hs,hd⟩ ⟨q,hq,ht,hq'⟩
    refine ⟨g + q,hg.add hq,hs.add ht,?_⟩
    rintro x (hx | hx)
    · exact (hd x hx).add hg hq hs ht
    · rw [add_comm]
      exact (hq' x hx).add hq hg ht hs
  · intro x _
    obtain ⟨V,hV,h⟩ := cutoff_chart hD x
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,h⟩

open MeasureTheory
open scoped NNReal ENNReal

/-- A regular zero with the correct sign is on the actual frontier. -/
theorem on_frontier (hD : Regular D) (hs : WeakSign D g) {x : Space}
    (hd : DefinesAt D g x) (hz : g x = 0) : x ∈ frontier D := by
  rw [hD.1.frontier_eq]
  refine ⟨?_, fun hx => (hd.1.mp hx).ne hz⟩
  by_contra hn
  have hmin : IsLocalMin g x := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact hz.le.trans ((hs y).2 (fun h => hy (subset_closure h)))
  exact hd.2 hz hmin.fderiv_eq_zero

def normal (g : Space → ℝ) (x : Space) : Space :=
  fun i => fderiv ℝ g x (Pi.single i 1)

def normalSq (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, (normal g x i)^2

theorem normalSq_pos {x : Space} (hn : fderiv ℝ g x ≠ 0) : 0 < normalSq g x := by
  obtain ⟨i,hi⟩ := SurfaceGrowth.exists_axis hn
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j => (normal g x j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))

/-- A sphere tangent at x has one of two possible centers at a fixed
radius. The sign of t distinguishes the two normal directions. -/
def center (g : Space → ℝ) (t : ℝ) (x : Space) : Space :=
  x - (t / Real.sqrt (normalSq g x)) • normal g x

theorem center_diff (hg : ContDiff ℝ 2 g) (t : ℝ) {x : Space}
    (hn : fderiv ℝ g x ≠ 0) : DifferentiableAt ℝ (center g t) x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ g) :=
    contDiffOn_univ.mp (hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num))
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun y => normal g y i) :=
    hd.clm_apply contDiff_const
  have hg' : ContDiff ℝ 1 (normal g) := contDiff_pi.mpr hc
  have hs : ContDiff ℝ 1 (normalSq g) := by
    unfold normalSq
    exact ContDiff.sum (fun i _ => (hc i).pow 2)
  have hp := normalSq_pos hn
  have hq : ContDiffAt ℝ 1 (fun y => t / Real.sqrt (normalSq g y)) x :=
    contDiffAt_const.div (hs.contDiffAt.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  have hu : ContDiffAt ℝ 1 (center g t) x :=
    contDiffAt_id.sub (hq.smul hg'.contDiffAt)
  exact hu.differentiableAt one_ne_zero

/-- The exceptional centers for each sign have volume zero because the
normal map is differentiable on a set of Hausdorff dimension at most two. -/
theorem center_null (hD : Regular D) (hg : ContDiff ℝ 2 g)
    (hs : WeakSign D g) (hd : ∀ x ∈ K, DefinesAt D g x) (t : ℝ) :
    volume (center g t '' {x | x ∈ K ∧ g x = 0}) = 0 := by
  let S := {x | x ∈ K ∧ g x = 0}
  have hf : S ⊆ frontier D := fun x hx => on_frontier hD hs (hd x hx.1) hx.2
  have hc : DifferentiableOn ℝ (center g t) S := fun x hx =>
    (center_diff hg t ((hd x hx.1).2 hx.2)).differentiableWithinAt
  have hh : dimH (center g t '' S) < ((3 : ℝ≥0) : ℝ≥0∞) :=
    hc.dimH_image_le.trans_lt ((dimH_mono hf).trans_lt
      (hD.frontier_dimH_le.trans_lt (by norm_num)))
  rw [← hausdorffMeasure_pi_real, Fintype.card_fin]
  simpa [S] using hausdorffMeasure_of_dimH_lt hh

def shifted (T : ℝ) (c x : Space) := sphereLevel T (x - c)

theorem shifted_smooth (T : ℝ) (c : Space) : ContDiff ℝ 2 (shifted T c) :=
  (sphere_smooth T).comp (contDiff_id.sub contDiff_const)

theorem shifted_deriv (T : ℝ) (c x v : Space) :
    fderiv ℝ (shifted T c) x v = ∑ i, 2 * (x i - c i) * v i := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hbase := ((shifted_smooth T c).differentiable two_ne_zero
    ((fun t : ℝ => x + t • v) 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (x i + t * v i - c i)^2)
      (2 * (x i - c i) * v i) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add
      (x i)).sub_const (c i)).fun_pow 2
  have hh : HasDerivAt ((shifted T c) ∘ (fun t : ℝ => x + t • v))
      (∑ i, 2 * (x i - c i) * v i) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i (t : ℝ) =>
      (x i + t * v i - c i)^2) (A' := fun i => 2 * (x i - c i) * v i)
      (fun i _ => hc i)).sub_const (T^2)
  simpa using hbase.unique hh

theorem shifted_axis (T : ℝ) (c x : Space) (i : Fin 3) :
    normal (shifted T c) x i = 2 * (x i - c i) := by
  rw [normal, shifted_deriv]
  simp [Pi.single_apply]

theorem shifted_regular (hT : 0 < T) (c x : Space) (hx : shifted T c x = 0) :
    fderiv ℝ (shifted T c) x ≠ 0 := by
  intro hn
  have he : x = c := by
    ext i
    have hi := shifted_axis T c x i
    rw [normal,hn] at hi
    change (0 : ℝ) = _ at hi
    linarith
  subst x
  simp [shifted,sphereLevel,hT.ne'] at hx

/-- Tangency forces the center onto one of the two normal images. -/
theorem tangent_center {x c : Space} (hn : fderiv ℝ g x ≠ 0)
    (hz : shifted T c x = 0)
    (hl : ¬ LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ (shifted T c) x]) :
    center g T x = c ∨ center g (-T) x = c := by
  rw [LinearIndependent.pair_iff' hn] at hl
  push Not at hl
  obtain ⟨s,hs⟩ := hl
  have he (i) : x i - c i = s / 2 * normal g x i := by
    have hi := shifted_axis T c x i
    unfold normal at hi
    rw [← hs] at hi
    change s * normal g x i = _ at hi
    linarith
  have hsphere : (∑ i, (x i - c i)^2) = T^2 := sub_eq_zero.mp hz
  have heq : (s/2 * Real.sqrt (normalSq g x))^2 = T^2 := by
    rw [mul_pow, Real.sq_sqrt (normalSq_pos hn).le, normalSq, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [← mul_pow, ← he i]).trans hsphere
  have ha (t : ℝ) (ht : s / 2 * Real.sqrt (normalSq g x) = t) : center g t x = c := by
    have hv : t / Real.sqrt (normalSq g x) = s / 2 :=
      (div_eq_iff (Real.sqrt_pos.mpr (normalSq_pos hn)).ne').mpr ht.symm
    ext i
    rw [center, hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← he i]
    ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp heq).imp (ha T) (ha (-T))

/-- For a fixed radius, some center in every ball about zero gives a
transverse cut. This uses no regular-value hypothesis. -/
theorem transverse_center (hD : Regular D) (hg : ContDiff ℝ 2 g)
    (hs : WeakSign D g) (hd : ∀ x ∈ K, DefinesAt D g x) (T : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball (0 : Space) r, ∀ x ∈ K, g x = 0 → shifted T c x = 0 →
      LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ (shifted T c) x] := by
  let S := {x | x ∈ K ∧ g x = 0}
  let bad := center g T '' S ∪ center g (-T) '' S
  have hn : volume bad = 0 :=
    measure_union_null (center_null hD hg hs hd T) (center_null hD hg hs hd (-T))
  have hsub : ¬ Metric.ball (0 : Space) r ⊆ bad := by
    intro h
    exact (Metric.measure_ball_pos volume (0 : Space) hr).not_ge ((measure_mono h).trans_eq hn)
  obtain ⟨c,hc,hgood⟩ := not_subset.mp hsub
  refine ⟨c,hc,fun x hx h₁ h₂ => ?_⟩
  by_contra hl
  apply hgood
  rcases tangent_center ((hd x hx).2 h₁) h₂ hl with h|h
  · exact Or.inl ⟨x,⟨hx,h₁⟩,h⟩
  · exact Or.inr ⟨x,⟨hx,h₁⟩,h⟩

/-- Fix the cutting radius first and vary the center by less than one.
The cap then contains the prescribed ball with a strict margin. -/
theorem completion (hD : Regular D) (hR : 0 < R) :
    ∃ E : Domain, E.val ⊆ D ∧
      closure E.val ⊆ Metric.closedBall 0 (2 * R + 4) ∧
      E.val ∩ Metric.ball 0 R = D ∩ Metric.ball 0 R := by
  let T := 2 * (R + 1) + 1
  have ht : 2 * (R+1) < T := lt_add_one _
  have hT : 0 < T := by unfold T; positivity
  let K := Metric.closedBall (0 : Space) (T+1)
  let W := Metric.ball (0 : Space) (T+2)
  have hw : K ⊆ W := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨g,hg,hs,hd⟩ := defining_on_compact hD (isCompact_closedBall (0 : Space) (T+2))
  have hdW (x) (hx : x ∈ W) : DefinesAt D g x := hd x (Metric.ball_subset_closedBall hx)
  have hdK (x) (hx : x ∈ K) := hdW x (hw hx)
  obtain ⟨c,hc,htr⟩ := transverse_center hD hg hs hdK T one_pos
  have hc' := Metric.mem_ball.mp hc
  have hcut (x : Space) (hx : shifted T c x < 0) : x ∈ K := by
    have hh := Metric.mem_closedBall.mp (sphere_inside hT (x - c) hx)
    rw [dist_zero_right, ← dist_eq_norm] at hh
    exact Metric.mem_closedBall.mpr ((dist_triangle x c 0).trans (add_le_add hh hc'.le))
  obtain ⟨hr,hm⟩ := sphere_margin (show 0 < R+1 by positivity) ht
  have hu (x) (hx : x ∈ Metric.ball (0 : Space) R) :
      shifted T c x ≤ -(T^2 - 3*(R+1)^2) := by
    apply hm (x-c)
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (dist_triangle_right x c 0).trans_lt (add_lt_add (Metric.mem_ball.mp hx) hc')
  obtain ⟨E,hsub,hcls,he⟩ := round_cut (isCompact_closedBall _ _) Metric.isOpen_ball hw
    hg.contDiffOn (shifted_smooth T c).contDiffOn (fun x hx => (hdW x hx).1) hcut
    (fun x hx => (hdK x hx).2) (fun x _ => shifted_regular hT c x) htr hr hu
  have heq : T + 1 = 2*R + 4 := by unfold T; ring
  exact ⟨E,hsub,by simpa only [K,heq] using hcls,he⟩

/-- Every regular open set admits a bounded regular completion on any
prescribed ball. No auxiliary geometric or probabilistic hypothesis is needed. -/
theorem exists_domain (hD : Regular D) (hR : 0 < R) :
    ∃ E : Domain, E.val ∩ Metric.ball 0 R = D ∩ Metric.ball 0 R := by
  obtain ⟨E,_,_,he⟩ := completion hD hR
  exact ⟨E,he⟩

/-- Agreement on an open set determines the two sides and the frontier on
every smaller set, in particular on the support of a prescribed trace test. -/
theorem agree_locally {E : Set Space} (hD : IsOpen D) (hE : IsOpen E)
    (ho : IsOpen W) (he : E ∩ W = D ∩ W) (hk : K ⊆ W) :
    K ∩ D = K ∩ E ∧ K ∩ exterior D = K ∩ exterior E ∧
      K ∩ frontier D = K ∩ frontier E := by
  have same (x : Space) (hx : x ∈ W) : x ∈ D ↔ x ∈ E := by
    have h : x ∈ D ∩ W ↔ x ∈ E ∩ W := by rw [he]
    simpa only [mem_inter_iff, hx, and_true] using h
  have cl (x : Space) (hx : x ∈ W) : x ∈ closure D ↔ x ∈ closure E := by
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    exact ⟨fun h => (h.and_eventually (ho.mem_nhds hx)).mono fun y hy => (same y hy.2).mp hy.1,
      fun h => (h.and_eventually (ho.mem_nhds hx)).mono fun y hy => (same y hy.2).mpr hy.1⟩
  have cut {A B : Set Space} (h : ∀ x ∈ W, x ∈ A ↔ x ∈ B) : K ∩ A = K ∩ B := by
    ext x
    exact ⟨fun hx => ⟨hx.1,(h x (hk hx.1)).mp hx.2⟩,
      fun hx => ⟨hx.1,(h x (hk hx.1)).mpr hx.2⟩⟩
  rw [hD.frontier_eq,hE.frontier_eq]
  exact ⟨cut same,cut (fun x hx => not_congr (cl x hx)),
    cut (fun x hx => and_congr (cl x hx) (not_congr (same x hx)))⟩

/-- Compact-set form of the completion with matching exterior and frontier. -/
theorem on_compact (hD : Regular D) (hk : IsCompact K) :
    ∃ E : Domain, E.val ⊆ D ∧ K ∩ D = K ∩ E.val ∧ K ∩ exterior D = K ∩ exterior E.val ∧
      K ∩ frontier D = K ∩ frontier E.val := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0 : Space)
  have hp : 0 < |r| + 1 := by positivity
  have hsub := hr.trans (Metric.closedBall_subset_ball
    ((le_abs_self r).trans_lt (lt_add_one _)))
  obtain ⟨E,hs,_,he⟩ := completion hD hp
  exact ⟨E,hs,agree_locally hD.1 E.property.1.1 Metric.isOpen_ball he hsub⟩

end QuarticField.RoundDomain
end
