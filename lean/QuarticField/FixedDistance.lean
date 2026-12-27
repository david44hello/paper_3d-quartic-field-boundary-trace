-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Enclosed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered

/-- For the fixed-distance comparison, the two assignments are in
the cut range. Centers and the common side w are in physical units.
The extra width w keeps the marked exterior sites outside the cover. -/
def AtWidth (p : Parameters) (w : ℝ) (n : ℕ) (D : ℝ) : Prop :=
  ∀ s (A : Torus n s → Prop) (C : Finset Space),
    (∀ c ∈ C, ∀ z : Site, dist (point n z) c ≤ 3*w/2 → A (Critical.wrap n s z)) →
    ∀ F : (Torus n s → ℝ) → ℝ, Measurable F → (∀ x, F x ∈ Icc 0 1) →
    (∀ φ ψ, (∀ z, (∃ c ∈ C, dist (point n z) c ≤ w/2) →
      φ (Critical.wrap n s z) = ψ (Critical.wrap n s z)) → F φ = F ψ) →
    ∀ y ∈ rangeSet (Out A) (mesh n), ∀ y' ∈ rangeSet (Out A) (mesh n),
    let E := Split.conditional A (interaction n adj) (Laplace.constant n s p.field)
      (quad p n _) (quartic p n _) (rangeSet (In A) (mesh n)) F
    E y ≤ Real.exp (D*C.card) * E y'

def FixedDistance (p : Parameters) : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1/4 → ∃ D, 0 ≤ D ∧ ∀ᶠ n in atTop, AtWidth p w n D

variable {p : Parameters} {n : ℕ} {B : Finset Site} {D w : ℝ} {K W : Set Space}

theorem FixedDistance.quarter (h : FixedDistance p) : QuarterComparison p := by
  obtain ⟨D,hD,he⟩ := h (1/4) (by norm_num) le_rfl
  refine ⟨D,hD,?_⟩
  filter_upwards [he] with n hn
  intro s A C ha F hf hb ho y hy z hz
  let f : Site → Space := fun c i => (c i : ℝ)/4
  have hsmall (c : Site) (j : Site) (hj : dist (point n j) (f c) ≤ 3*(1/4)/2) :
      ∀ i, |4*point n j i - c i| ≤ 3/2 := by
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num)] at hj
    intro i
    have ht := hj i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at ht
    unfold f at ht
    rw [abs_le]; constructor <;> linarith
  have hlarge (j : Site) (hj : inCells n C j) :
      ∃ c ∈ C.image f, dist (point n j) c ≤ 1/4/2 := by
    obtain ⟨c,hc,hj⟩ := hj
    refine ⟨f c,Finset.mem_image_of_mem f hc,?_⟩
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    have ht := abs_le.mp (hj i)
    unfold f
    constructor <;> linarith
  have eq : (C.image f).card = C.card := by
    apply Finset.card_image_of_injective
    intro c c' h
    funext i
    have ht : (c i:ℝ)/4 = (c' i:ℝ)/4 := congrFun h i
    exact_mod_cast (show (c i:ℝ) = c' i by linarith)
  have hh := hn s A (C.image f) (fun v hv j hj => by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    exact ha c hc j (hsmall c j hj)) F hf hb
    (fun φ ψ hφ => ho φ ψ (fun j hj => hφ j (hlarge j hj))) y hy z hz
  rw [eq] at hh
  exact hh

theorem cover_compact (hk : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/4 ∧ ∃ C : Finset Space,
      (∀ x ∈ K, ∃ c ∈ C, dist x c ≤ w/2) ∧
      ∀ c ∈ C, ∀ x, dist x c ≤ 3*w/2 → x ∈ W := by
  obtain ⟨δ,hδ,h⟩ := hk.exists_thickening_subset_open ho hs
  let w := min (δ/2) (1/4)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨T,hT,ht,hcover⟩ := hk.finite_cover_balls (half_pos hw)
  refine ⟨w,hw,min_le_right _ _,ht.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hmem,hball⟩ := Set.mem_iUnion.mp hc
    exact ⟨c, ht.mem_toFinset.mpr hmem,(Metric.mem_ball.mp hball).le⟩
  · intro c hc x hx
    refine h (Metric.mem_thickening_iff.mpr ⟨c,hT (ht.mem_toFinset.mp hc),?_⟩)
    linarith only [hδ,hx, show w ≤ δ/2 from min_le_left _ _]

def LocalTest (n : ℕ) (B : Finset Site) (K : Set Space) (F : (↥B → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∀ φ, F φ ∈ Icc 0 1) ∧ ∀ φ ψ,
    (∀ i : ↥B, point n i.val ∈ K → φ i = ψ i) → F φ = F ψ

theorem fits_some (n : ℕ) (B : Finset Site) : ∃ s, TorusChart.Fits n s B := by
  refine ⟨B.sup Geometry.radius + 1,fun i hi => ?_⟩
  have hu : Geometry.radius i ≤ B.sup Geometry.radius := Finset.le_sup (f := Geometry.radius) hi
  have he : side (B.sup Geometry.radius + 1) ≤ period n (B.sup Geometry.radius + 1) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold side at he
  omega

theorem FixedDistance.pins (h : FixedDistance p) (hk : IsCompact K) (ho : IsOpen W)
    (hs : K ⊆ W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ B : Finset Site,
      (∀ z, point n z ∈ W → z ∈ B) → ∀ F, LocalTest n B K F →
      ∀ η ζ : Pins B, admissible n η → admissible n ζ →
      (∫ φ, F φ ∂(cutPinned p n B η).toMeasure) ≤
        C * (∫ φ, F φ ∂(cutPinned p n B ζ).toMeasure) := by
  obtain ⟨w,hw,hw',C,hC,hc⟩ := cover_compact hk ho hs
  obtain ⟨D,_,hD⟩ := h w hw hw'
  refine ⟨Real.exp (D*C.card),(Real.exp_pos _).le,?_⟩
  filter_upwards [hD] with n hn
  intro B hB F hf η ζ hη hζ
  obtain ⟨s,fit⟩ := fits_some n B
  let d := TorusChart.chart fit p
  obtain ⟨y,hy,ey⟩ := pins_extend fit p hη
  obtain ⟨z,hz,ez⟩ := pins_extend fit p hζ
  have ha (c) (hc' : c ∈ C) (u : Site) (hu : dist (point n u) c ≤ 3*w/2) :
      d.A (Critical.wrap n s u) := by
    have hmem := hB u (hc c hc' _ hu)
    change Critical.coord (Critical.wrap n s u) ∈ B
    rw [show Critical.coord (Critical.wrap n s u) = u from fit.free ⟨u,hmem⟩]
    exact hmem
  have hh := hn s d.A C ha (F ∘ d.read) (hf.1.comp d.measurable) (fun _ => hf.2.1 _)
    (fun φ ψ eq => hf.2.2 (d.read φ) (d.read ψ) fun i hi => eq i.val (hC _ hi)) y hy z hz
  change d.pin y = η at ey
  change d.pin z = ζ at ez
  rw [← ey,← ez]
  exact ((d.transport F y).symm.trans_le hh).trans_eq
    (congrArg (Real.exp (D*C.card) * ·) (d.transport F z))

end Comparison

end QuarticField
end
