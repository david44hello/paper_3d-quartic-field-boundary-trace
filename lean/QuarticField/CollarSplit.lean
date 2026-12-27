-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff
namespace QuarticField

/-- Multiply a test by a smooth cutoff which is one on a compact set
and supported strictly inside a prescribed open set. -/
private theorem cutoff_test (f : Test) {K U : Set Space} (hk : IsCompact K)
    (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ g : Test, g ∈ regionTests U ∧ tsupport g ⊆ tsupport f ∧
      (∀ x ∈ K, g x = f x) ∧ ∀ x, ∃ a ∈ Icc (0 : ℝ) 1, g x = f x * a := by
  obtain ⟨V, hv, hkv, hvu, _⟩ := exists_open_between_and_isCompact_closure hk hu hs
  obtain ⟨u, hdiff, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv hk.isClosed hkv
  let g : Test := ⟨fun x => f x * u x, f.contDiff.mul hdiff,
    f.hasCompactSupport.mul_right (f' := u), fun _ _ => trivial⟩
  have ht : tsupport u ⊆ U := by rwa [tsupport, hsupp]
  refine ⟨g, ?_, tsupport_mul_subset_left (f := f) (g := u), ?_,
    fun x => ⟨u x, hrange (mem_range_self x), rfl⟩⟩
  · exact (tsupport_mul_subset_right (f := f) (g := u)).trans ht
  · intro x hx
    change f x * u x = f x
    rw [(hone x).mp hx, mul_one]

/-- Split a signed test on the two sides of a prescribed open collar.
Off the collar the split is exact, and on it the error is bounded by the test. -/
theorem collar_split_at (D : Domain) (f : Test) {W : Set Space}
    (hw : IsOpen W) (hs : frontier D.val ⊆ W) :
    ∃ g h : Test, g ∈ regionTests D.val ∧ h ∈ regionTests (exterior D.val) ∧
      tsupport (f - g - h) ⊆ tsupport f ∧
      (∀ x, |(f - g - h) x| ≤ |f x|) ∧ ∀ x ∉ W, (f - g - h) x = 0 := by
  have ho := D.property.1.1
  rw [ho.frontier_eq] at hs
  let K := tsupport f ∩ Wᶜ
  have hk : IsCompact K := f.hasCompactSupport.isCompact.inter_right hw.isClosed_compl
  have hin : K ∩ closure D.val ⊆ D.val :=
    fun _ hx => by_contra fun hn => hx.1.2 (hs ⟨hx.2, hn⟩)
  have hout : K ∩ D.valᶜ ⊆ exterior D.val :=
    fun _ hx hcl => hx.1.2 (hs ⟨hcl, hx.2⟩)
  obtain ⟨g, hg, hgf, eg, bg⟩ := cutoff_test f (hk.inter_right isClosed_closure) ho hin
  obtain ⟨h, hh, hhf, eh, bh⟩ :=
    cutoff_test f (hk.inter_right ho.isClosed_compl) isClosed_closure.isOpen_compl hout
  have hsupp : tsupport (f - g - h) ⊆ tsupport f :=
    (tsupport_sub (f - g) h).trans (union_subset
      ((tsupport_sub f g).trans (union_subset Subset.rfl hgf)) hhf)
  refine ⟨g, h, hg, hh, hsupp, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, he⟩ := bg x
    obtain ⟨b, hb, he'⟩ := bh x
    have hc : |1 - a - b| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
    change |f x - g x - h x| ≤ |f x|
    rw [he, he', show f x - f x * a - f x * b = f x * (1 - a - b) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  · intro x hx
    by_cases hf : x ∈ tsupport f
    · have hK : x ∈ K := ⟨hf, hx⟩
      change f x - g x - h x = 0
      by_cases hd : x ∈ D.val
      · have hz : h x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht => hh ht (subset_closure hd)
        rw [eg x ⟨hK, subset_closure hd⟩, hz, sub_self, sub_zero]
      · have hz : g x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hd (hg ht)
        rw [hz, eh x ⟨hK, hd⟩, sub_zero, sub_self]
    · exact image_eq_zero_of_notMem_tsupport fun ht => hf (hsupp ht)

/-- The collar decomposition for gluing. The only measure hypothesis is
that the boundary has zero volume. The two sequences may be signed. -/
theorem collar_split (D : Domain) (f : Test) (hnull : volume (frontier D.val) = 0) :
    ∃ g h : ℕ → Test, (∀ n, g n ∈ regionTests D.val) ∧
      (∀ n, h n ∈ regionTests (exterior D.val)) ∧
      (∀ n, tsupport (f - g n - h n) ⊆ tsupport f) ∧
      Tendsto (fun n => ∫ x, ((f - g n - h n) x) ^ 2) atTop (𝓝 0) := by
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W := fun n => Metric.thickening (δ n) (frontier D.val)
  choose g h hs using fun n : ℕ =>
    collar_split_at D f (W := W n) Metric.isOpen_thickening
      (Metric.self_subset_thickening (by unfold δ; positivity) _)
  refine ⟨g, h, fun n => (hs n).1, fun n => (hs n).2.1, fun n => (hs n).2.2.1, ?_⟩
  let r := fun n => f - g n - h n
  have hi : Integrable (fun x => f x ^ 2) (volume : Measure Space) :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using f.hasCompactSupport.mul_right (f' := f))
  have hb (n : ℕ) (x : Space) : ‖r n x ^ 2‖ ≤ f x ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hs n).2.2.2.1 x)
  have hae : ∀ᵐ x ∂(volume : Measure Space), x ∉ frontier D.val := by
    rw [ae_iff]
    simpa using hnull
  have ht : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun n => r n x ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hae] with x hx
    obtain ⟨a, ha, hball⟩ :=
      Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds ha)] with n hn
    have hout : x ∉ W n := by
      intro hmem
      obtain ⟨y, hy, hyx⟩ := Metric.mem_thickening_iff.mp hmem
      exact hball (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (hyx.trans hn))) hy
    have hz : r n x = 0 := (hs n).2.2.2.2 x hout
    simp [hz]
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun n x => r n x ^ 2) (f := fun _ => (0 : ℝ)) (fun x => f x ^ 2)
    (fun n => ((r n).continuous.pow 2).aestronglyMeasurable) hi
    (fun n => ae_of_all _ (hb n)) ht
  simpa only [integral_zero] using hlim

end QuarticField
end
