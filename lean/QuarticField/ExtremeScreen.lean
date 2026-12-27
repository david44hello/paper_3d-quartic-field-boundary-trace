-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ScreenBox
public import QuarticField.CutResample
public import QuarticField.Localized

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField.ExtremeScreen
open Prediction SoftOrder ExteriorTests GridSurface RecoverSpin

variable {D : Set Space} {n R L : ℕ} {B Q : Finset Site} {p : Parameters}
  {F H : Field → ℝ} {b : Bool} {δ : ℝ}

/-- Sites in the cube whose physical points lie in D and outside its frontier layer. -/
def core (D : Set Space) (R n : ℕ) : Finset Site :=
  (cube n R).filter fun x => point n x ∈ D ∧ x ∉ siteActive n (frontier D)

theorem mem_core {x : Site} :
    x ∈ core D R n ↔ x ∈ cube n R ∧ point n x ∈ D ∧ x ∉ siteActive n (frontier D) :=
  Finset.mem_filter

theorem core_subset (D : Set Space) (R n : ℕ) : core D R n ⊆ cube n R :=
  Finset.filter_subset _ _

/-- Every variable pin of the core lies on the original separating layer. -/
theorem pin_layer {x : Site} (hx : x ∈ exteriorSites (core D R n)) (hi : x ∈ cube n R) :
    point n x ∈ D ∧ x ∈ siteActive n (frontier D) := by
  obtain ⟨y, hy, h⟩ := TorusChart.exterior_neighbor hx
  obtain ⟨_, hin, hoff⟩ := mem_core.mp hy
  have hd : point n x ∈ D := by
    by_contra he
    exact hoff (site_separation h hin he).1
  exact ⟨hd, by_contradiction fun he =>
    (Finset.mem_sdiff.mp hx).2 (mem_core.mpr ⟨hi, hd, he⟩)⟩

def extreme (b : Bool) (n : ℕ) : ℝ :=
  if b then (mesh n)⁻¹ else -(mesh n)⁻¹

/-- Read pins inside the fixed cube from the field and put the extremal
boundary value on the other exterior neighbours of B. -/
def localPins (b : Bool) (n R : ℕ) (B : Finset Site) (X : Field) : Pins B :=
  fun j => if j.val ∈ cube n R then X (spinTest n j.val) / mesh n ^ 3 else extreme b n

def predict (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site) (F : Field → ℝ)
    (X : Field) : ℝ :=
  ∫ x, signed b F (boxField n B x) ∂(pinned p n B (localPins b n R B X)).toMeasure

def v (p : Parameters) (b : Bool) (D : Set Space) (F : Field → ℝ) (R n : ℕ) : Field → ℝ :=
  predict p b n R (core D R n) F

theorem predict_signed (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site) (F : Field → ℝ) :
    predict p b n R B F = signed b (fun X =>
      ∫ x, F (boxField n B x) ∂(pinned p n B (localPins b n R B X)).toMeasure) := by
  funext X
  cases b <;> simp [predict, signed, integral_neg]

theorem signed_meas (b : Bool) (hf : Measurable F) : Measurable (signed b F) := by
  cases b
  · exact hf.neg
  · exact hf

theorem signed_bound (b : Bool) (hf : Prediction.unit F) (X : Field) : |signed b F X| ≤ 1 := by
  cases b <;> simpa [signed] using hf.norm X

theorem predict_meas (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site)
    (hf : Measurable F) : Measurable (predict p b n R B F) := by
  have hm : Measurable (localPins b n R B) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j.val ∈ cube n R
    · simp only [localPins, ite_eq_left h]
      exact (measurable_pi_apply _).div_const _
    · simp only [localPins, ite_eq_right h]
      exact measurable_const
  exact (MixIntegral.mean_measurable p n B ((signed_meas b hf).comp
    (measurable_boxField n B))).comp hm

theorem predict_bound (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site)
    (hf : Prediction.unit F) (X : Field) : |predict p b n R B F X| ≤ 1 :=
  BoxSampling.bound _ fun _ => signed_bound b hf _

/-- On the original layer in the cube, no spins of any auxiliary
completion enter the observable. -/
theorem v_congr (p : Parameters) (b : Bool) (D : Set Space) (F : Field → ℝ) (R n : ℕ)
    {X Y : Field} (h : ∀ j ∈ cube n R, j ∈ siteActive n (frontier D) →
      X (spinTest n j) = Y (spinTest n j)) :
    v p b D F R n X = v p b D F R n Y := by
  have eq : localPins b n R (core D R n) X = localPins b n R (core D R n) Y := by
    funext j
    by_cases hi : j.val ∈ cube n R
    · simp [localPins, hi, h _ hi (pin_layer j.property hi).2]
    · simp [localPins, hi]
  rw [v, predict, predict, eq]

namespace SubsetChart
open Split BlockChart

/-- The core can meet a face of the fixed cube. Its exterior sites split
into free coordinates of that cube and fixed pins outside it. -/
def inside (B : Finset Site) (i : ↥Q) : Prop := i.val ∈ B

def equiv (sub : B ⊆ Q) : ↥B ≃ In (inside (Q := Q) B) where
  toFun i := ⟨⟨i.val, sub i.property⟩, i.property⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Edge (B Q : Finset Site) := ↥(exteriorSites Q) ⊕ Out (inside (Q := Q) B)

def loc : Edge B Q → Site := Sum.elim Subtype.val (fun i => i.val.val)

theorem external (sub : B ⊆ Q) {j : Site} (hj : j ∈ exteriorSites B) (ho : j ∉ Q) :
    j ∈ exteriorSites Q := by
  obtain ⟨i, hi, ha⟩ := TorusChart.exterior_neighbor hj
  exact Shifted.boundary (sub hi) ho ha

def edge (sub : B ⊆ Q) (j : ↥(exteriorSites B)) : Edge B Q :=
  if h : j.val ∈ Q then
    .inr ⟨⟨j.val, h⟩, (Finset.mem_sdiff.mp j.property).2⟩
  else .inl ⟨j.val, external sub j.property h⟩

theorem loc_edge (sub : B ⊆ Q) (j : ↥(exteriorSites B)) : loc (edge sub j) = j.val := by
  unfold edge
  split <;> rfl

theorem edge_inj (sub : B ⊆ Q) : Function.Injective (edge sub) := by
  intro i j he
  exact Subtype.ext ((loc_edge sub i).symm.trans ((congrArg loc he).trans (loc_edge sub j)))

theorem edge_range (sub : B ⊆ Q) (i : ↥B) (j : Edge B Q) (ha : adj i.val (loc j)) :
    j ∈ Set.range (edge sub) := by
  cases j with
  | inl j =>
    have ho := (Finset.mem_sdiff.mp j.property).2
    have hj := Shifted.boundary i.property (show j.val ∉ B from fun h => ho (sub h)) ha
    exact ⟨⟨j.val, hj⟩, by simp [edge, ho]⟩
  | inr j =>
    have hj := Shifted.boundary i.property (show j.val.val ∉ B from j.property) ha
    exact ⟨⟨j.val.val, hj⟩, by simp [edge, j.val.property]⟩

def pins (sub : B ⊆ Q) (η : Pins Q) (y : Out (inside (Q := Q) B) → ℝ) : Pins B :=
  fun j => Sum.elim η y (edge sub j)

theorem incoming (sub : B ⊆ Q) (p : Parameters) (n : ℕ) (η : Pins Q)
    (y : Out (inside (Q := Q) B) → ℝ) (i : ↥B) :
    Split.source (inside B) (Cut.freeBonds n Q) (PinOrder.source p n Q η) y (equiv sub i) =
      PinOrder.source p n B (pins sub η y) i := by
  let f : Edge B Q → ℝ := fun j => interaction n adj i.val (loc j) * Sum.elim η y j
  have he : (∑ j : ↥(exteriorSites B), interaction n adj i.val j.val * pins sub η y j) =
      ∑ j, f j := by
    refine Fintype.sum_of_injective (edge sub) (edge_inj sub) _ _ ?_ ?_
    · intro j hj
      have hn : ¬adj i.val (loc j) := fun h => hj (edge_range sub i j h)
      simp [f, interaction, hn]
    · intro j
      rw [show f (edge sub j) = interaction n adj i.val (loc (edge sub j)) * pins sub η y j
        from rfl, loc_edge]
  rw [Split.source, PinOrder.source, PinOrder.source, he, Fintype.sum_sum_type, add_assoc]
  rfl

def chart (sub : B ⊆ Q) (p : Parameters) (n : ℕ) (η : Pins Q) (he : admissible n η) :
    Chart p n B (Cut.freeBonds n Q) (PinOrder.source p n Q η) where
  A := inside B
  e := equiv sub
  pin := pins sub η
  good y hy j := by
    unfold pins
    cases edge sub j with
    | inl k => exact he k
    | inr k =>
      rw [← one_div]
      exact hy k (Finset.mem_univ _)
  bonds _ _ := rfl
  fields := incoming sub p n η

end SubsetChart

/-- Order toward the chosen extremal boundary. -/
def Toward {α : Type*} [LE α] (b : Bool) (x y : α) : Prop :=
  if b then x ≤ y else y ≤ x

theorem toward_pi {I : Type} {x y : I → ℝ} (h : ∀ i, Toward b (x i) (y i)) :
    Toward b x y := by
  cases b <;> exact fun i => h i

theorem toward_apply {I : Type} {x y : I → ℝ} (h : Toward b x y) (i : I) :
    Toward b (x i) (y i) := by
  cases b <;> exact h i

theorem toward_extreme {x : ℝ} (hx : |x| ≤ (mesh n)⁻¹) (b : Bool) :
    Toward b x (extreme b n) := by
  cases b
  · exact (abs_le.mp hx).1
  · exact (abs_le.mp hx).2

theorem signed_mono (b : Bool) (n : ℕ) (B : Finset Site) (hf : IncreasingCylinder F)
    (x y : ↥B → ℝ) (h : Toward b x y) :
    signed b F (boxField n B x) ≤ signed b F (boxField n B y) := by
  cases b
  · exact neg_le_neg (PinOrder.box_monotone n B hf (a := y) (b := x) h)
  · exact PinOrder.box_monotone n B hf (a := x) (b := y) h

/-- Both signs and both cut conventions use the same pin comparison. -/
theorem monotone_law (cut : Bool) (p : Parameters) {η ζ : Pins B}
    (hη : Toward b η ζ) {G : (↥B → ℝ) → ℝ} (hg : Measurable G)
    (hb : ∀ x, |G x| ≤ 1) (hmono : ∀ x y, Toward b x y → G x ≤ G y) :
    (∫ x, G x ∂(BoxSampling.law cut p n B η).toMeasure) ≤
      ∫ x, G x ∂(BoxSampling.law cut p n B ζ).toMeasure := by
  have rel {u v : Pins B} (hu : u ≤ v) :
      Association.Related (BoxSampling.law cut p n B u).toMeasure
        (BoxSampling.law cut p n B v).toMeasure := by
    cases cut
    · exact PinOrder.increasing p n B hu
    · exact PinOrder.cut_increasing p n B hu
  have hi (u) := BoxSampling.bounded_int (BoxSampling.law cut p n B u).toMeasure hg hb
  cases b
  · have h := (rel (u := ζ) (v := η) hη).monotone hg.neg
      (fun x y h => neg_le_neg (hmono y x h)) (hi ζ).neg (hi η).neg
    simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using h
  · exact (rel (u := η) (v := ζ) hη).monotone hg (fun x y h => hmono x y h) (hi η) (hi ζ)

theorem localPins_mono (b : Bool) (n R : ℕ) (B : Finset Site)
    {x y : Spins n R} (h : Toward b x y) :
    Toward b (localPins b n R B (boxField n (cube n R) x))
      (localPins b n R B (boxField n (cube n R) y)) := by
  apply toward_pi
  intro j
  by_cases hj : j.val ∈ cube n R
  · simp only [localPins, ite_eq_left hj]
    rw [CommonTrace.one_site_box (n := n) ⟨j.val,hj⟩ x,
      CommonTrace.one_site_box (n := n) ⟨j.val,hj⟩ y]
    exact toward_apply h _
  · simp [localPins, hj, Toward]

theorem predict_mono (p : Parameters) (b : Bool) (n R : ℕ) (B : Finset Site)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F)
    (x y : Spins n R) (h : Toward b x y) :
    predict p b n R B F (boxField n (cube n R) x) ≤
      predict p b n R B F (boxField n (cube n R) y) :=
  monotone_law (n := n) false p (localPins_mono b n R B h)
    ((signed_meas b hu.1).comp (measurable_boxField _ _))
    (fun _ => signed_bound b hu _) (signed_mono b n B hf)

section Conditional
open BlockChart Split Buffered Comparison

/-- The restricted resampling identity with a multiplier measurable off
the resampled block. No conditioning at exceptional pin values is needed. -/
theorem cut_product {η : Pins Q}
    (c : Chart p n B (Cut.freeBonds n Q) (PinOrder.source p n Q η))
    {G : (↥B → ℝ) → ℝ} (hg : Measurable G) (bg : ∀ x, |G x| ≤ 1)
    {Y : (↥Q → ℝ) → ℝ} (hy : Measurable Y) (by' : ∀ x, |Y x| ≤ 1)
    (outside : ∀ φ ψ, (∀ i, ¬c.A i → φ i = ψ i) → Y φ = Y ψ) :
    (∫ φ, G (c.read φ) * Y φ ∂(cutPinned p n Q η).toMeasure) =
      ∫ φ, (∫ x, G x ∂(cutPinned p n B (c.pin (right c.A φ))).toMeasure) * Y φ
        ∂(cutPinned p n Q η).toMeasure := by
  let J := Cut.freeBonds n Q
  let h := PinOrder.source p n Q η
  let r := quad p n ↥Q
  let l := quartic p n ↥Q
  let Z (φ : ↥Q → ℝ) := G (c.read φ) * Y φ
  have hz : Measurable Z := (hg.comp c.measurable).mul hy
  have bz (φ) : |Z φ| ≤ 1 := by
    rw [show Z φ = G (c.read φ) * Y φ from rfl, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by' φ)).trans (bg _)
  have hp (y) : 0 < Split.law c.A J h r l y (rangeSet (In c.A) (mesh n)) :=
    BlockChart.pos p n (Jl c.A J) (Split.source c.A J h y)
  have eq := cut_resample c.A J h r l (fun _ _ => Cut.bonds_symm _ _ _) (qpos p n)
    (range_meas _ _) (range_meas (Out c.A) (mesh n)) hp hz bz
  rw [← Shifted.pin_eq, cutVolume, all_split c.A]
  refine eq.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
  let y := right c.A φ
  have same (x : In c.A → ℝ) : Y (join c.A x y) = Y φ :=
    outside _ _ (fun i hi => join_right c.A x y ⟨i, hi⟩)
  change Split.conditional c.A J h r l _ Z y =
    (∫ x, G x ∂(cutPinned p n B (c.pin y)).toMeasure) * Y φ
  rw [← c.transport G y]
  unfold Split.conditional Z
  simp only [same, integral_mul_const, Function.comp_apply]
  rfl

/-- The restriction to any subset preserves every test supported on it.
The inclusion is allowed to touch the boundary of Q. -/
theorem restrict_supported (sub : B ⊆ Q) (hf : Supported n B F) (φ : ↥Q → ℝ) :
    F (boxField n Q φ) = F (boxField n B (fun i => φ ⟨i.val, sub i.property⟩)) := by
  apply hf
  intro f h
  let e : ↥B → ↥Q := fun i => ⟨i.val, sub i.property⟩
  have hi : Function.Injective e := fun _ _ he =>
    Subtype.ext (congrArg (fun x : ↥Q => x.val) he)
  unfold boxField
  congr 1
  symm
  refine Fintype.sum_of_injective e hi _ _ ?_ (fun _ => rfl)
  intro i hi
  have hz : f (point n i.val) = 0 := by
    by_contra hn
    exact hi ⟨⟨i.val, h _ hn⟩, rfl⟩
  rw [hz, zero_mul]

theorem signed_supported (b : Bool) (hf : Supported n B F) : Supported n B (signed b F) := by
  intro X Y h
  cases b <;> simp [signed, hf X Y h]

theorem restrict_room (room : Shifted.Room B Q 0) (hf : Supported n B F) (φ : ↥Q → ℝ) :
    F (boxField n Q φ) = F (boxField n B (BoxSampling.restrictSpins room φ)) := by
  have sub : B ⊆ Q := fun x hx => by simpa using room.free x hx
  rw [restrict_supported sub hf φ]
  congr 2
  funext i
  exact congrArg φ (Subtype.ext (add_zero i.val).symm)

theorem outside_core (inside : ∀ x ∈ B, point n x ∈ D)
    (hh : Test01 (exterior D) H) (φ ψ : ↥Q → ℝ)
    (he : ∀ i : ↥Q, ¬Shifted.inside B 0 i → φ i = ψ i) :
    H (boxField n Q φ) = H (boxField n Q ψ) := by
  apply Prediction.test_congr hh
  intro f hf
  unfold boxField
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (point n i.val) = 0
  · simp [h]
  have hne : ¬Shifted.inside B 0 i := by
    intro hi
    have hB : i.val - 0 ∈ B := hi
    rw [sub_zero] at hB
    exact hf (subset_tsupport _ h) (subset_closure (inside _ hB))
  rw [he i hne]

end Conditional

def CutSmall (p : Parameters) (n R : ℕ) (ε : ℝ) : Prop :=
  ∀ B ⊆ cube n R, ∀ η : Pins B, admissible n η →
    ∀ G : (↥B → ℝ) → ℝ, Measurable G → (∀ x, |G x| ≤ 1) →
      |(∫ x, G x ∂(cutPinned p n B η).toMeasure) -
        ∫ x, G x ∂(pinned p n B η).toMeasure| ≤ ε

/-- Uniform in the core and all admissible pins. Only the fixed cube's
cardinality enters the error. -/
theorem cut_small (p : Parameters) (spin : Inputs.SpinInequalities) (R : ℕ)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, CutSmall p n R ε := by
  obtain ⟨c, hc, h⟩ := Cut.pinned_cost p Free.green_bounds spin.finite
  filter_upwards [h, (cut_error_vanishes R hc).eventually (gt_mem_nhds (half_pos he))]
    with n hn ht
  intro B hB η hη G hg hb
  have cost := ((hn B η hη).2 Finset.univ).2.1
  rw [admitted_eq, Finset.card_univ, Fintype.card_coe] at cost
  have small := cost.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card hB)) (by norm_num : (0 : ℝ) ≤ 2))
    (Real.exp_pos _).le).trans ht.le)
  rw [abs_sub_comm]
  refine (PinOrder.condition_error (pinned p n B η).toMeasure (cutPinned p n B η).toMeasure
    (cut_measurable n B)
    (cutEvent_pos p n B η) rfl G hg hb).trans ?_
  linarith only [small]

section Bounds
variable {ε : ℝ}

private theorem integrate_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g h : Ω → ℝ}
    (mg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (mh : Measurable h) (bh : ∀ x, |h x| ≤ 1)
    (le : ∀ᵐ x ∂μ, g x ≤ h x + ε) :
    (∫ x, g x ∂μ) ≤ (∫ x, h x ∂μ) + ε := by
  have hi := BoxSampling.bounded_int μ mh bh
  have h := integral_mono_ae (BoxSampling.bounded_int μ mg bg) (hi.add (integrable_const ε)) le
  simpa only [Pi.add_apply, integral_add hi (integrable_const ε), integral_const,
    probReal_univ, one_smul] using h

private theorem raw_order (room : Shifted.Room B Q 0) {φ : ↥Q → ℝ}
    (hφ : φ ∈ cutEvent n Q) (b : Bool) (R : ℕ) :
    Toward b (BoxSampling.rawPins room φ) (localPins b n R B (boxField n Q φ)) := by
  apply toward_pi
  intro j
  by_cases hj : j.val ∈ cube n R
  · have he := CommonTrace.one_site_box (n := n) (Shifted.layer room j).val φ
    change boxField n Q φ (spinTest n (j.val + 0)) / mesh n ^ 3 =
      BoxSampling.rawPins room φ j at he
    rw [add_zero] at he
    rw [localPins, ite_eq_left hj, he]
    cases b <;> exact le_rfl
  · rw [localPins, ite_eq_right hj]
    exact toward_extreme (hφ (Shifted.layer room j).val) b

private theorem mul_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

/-- The exterior test is unchanged under resampling. Moving all neighbours
outside Q_R to the appropriate extreme increases the signed prediction. -/
theorem upper_core (b : Bool) (small : CutSmall p n R ε) (he : 0 ≤ ε)
    (sub : B ⊆ cube n R) (inside : ∀ x ∈ B, point n x ∈ D)
    (room : Shifted.Room B Q 0) (η : Pins Q)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F) (supp : Supported n B F)
    (hh : Test01 (exterior D) H) :
    let μ := (cutPinned p n Q η).toMeasure
    (∫ φ, signed b F (boxField n Q φ) * H (boxField n Q φ) ∂μ) ≤
      (∫ φ, predict p b n R B F (boxField n Q φ) * H (boxField n Q φ) ∂μ) + ε := by
  let c := Shifted.chart room p n η
  let G := signed b F ∘ boxField n B
  let Y := H ∘ boxField n Q
  let U := predict p b n R B F ∘ boxField n Q
  let V (φ : ↥Q → ℝ) := ∫ x, G x ∂(cutPinned p n B (BoxSampling.rawPins room φ)).toMeasure
  have hg : Measurable G := (signed_meas b hu.1).comp (measurable_boxField n B)
  have bg (x) : |G x| ≤ 1 := signed_bound b hu _
  have hy : Measurable Y := hh.basic.1.comp (measurable_boxField n Q)
  have by' (φ) : |Y φ| ≤ 1 := Prediction.unit.norm hh.basic _
  have hv : Measurable V := (BoxSampling.mean_measurable true p n B hg).comp
    (BoxSampling.raw_measurable room)
  have hU : Measurable U := (predict_meas p b n R B hu.1).comp (measurable_boxField n Q)
  have eq := cut_product c hg bg hy by' (outside_core inside hh)
  dsimp only
  simp_rw [restrict_room room (signed_supported b supp)]
  refine eq.trans_le (integrate_le _ (hv.mul hy)
    (fun φ => mul_bound (BoxSampling.bound _ bg) (by' φ)) (hU.mul hy)
    (fun φ => mul_bound (predict_bound p b n R B hu _) (by' φ)) ?_)
  filter_upwards [BoundaryCost.cut_support p n Q η] with φ hφ
  have ha : admissible n (BoxSampling.rawPins room φ) :=
    fun j => hφ (Shifted.layer room j).val
  have err := (abs_le.mp (small B sub _ ha G hg bg)).2
  have ord := monotone_law (n := n) false p (raw_order room hφ b R) hg bg (signed_mono b n B hf)
  have step : V φ ≤ U φ + ε := by
    change V φ - _ ≤ ε at err
    change _ ≤ U φ at ord
    exact (sub_le_iff_le_add'.mp err).trans (add_le_add ord le_rfl)
  have yh : Y φ ∈ Icc 0 1 := hh.basic.2 _
  change V φ * Y φ ≤ U φ * Y φ + ε
  refine (mul_le_mul_of_nonneg_right step yh.1).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right he yh.2)

private theorem fixed_pin_eq (sub : B ⊆ cube n R) (p : Parameters) (b : Bool)
    (φ : Spins n R) :
    let c := SubsetChart.chart sub p n (fixedPins n R b) (fixed_admissible n R b)
    c.pin (Split.right c.A φ) = localPins b n R B (boxField n (cube n R) φ) := by
  funext j
  change Sum.elim (fixedPins n R b) (Split.right (SubsetChart.inside B) φ)
    (SubsetChart.edge sub j) = _
  by_cases hj : j.val ∈ cube n R
  · rw [localPins, ite_eq_left hj, CommonTrace.one_site_box (n := n) ⟨j.val, hj⟩ φ,
      SubsetChart.edge, dite_eq_left hj]
    rfl
  · rw [localPins, ite_eq_right hj, SubsetChart.edge, dite_eq_right hj]
    rfl

private theorem fixed_admits (b : Bool) (B : Finset Site) {φ : Spins n R}
    (hφ : φ ∈ cutEvent n (cube n R)) :
    admissible n (localPins b n R B (boxField n (cube n R) φ)) := by
  intro j
  by_cases hj : j.val ∈ cube n R
  · rw [localPins, ite_eq_left hj, CommonTrace.one_site_box (n := n) ⟨j.val,hj⟩ φ]
    exact hφ _
  · rw [localPins, ite_eq_right hj]
    cases b <;> simp [extreme, abs_of_pos (mesh_pos n)]

/-- Resample B in the fixed extremal box, keeping the fixed values at
the cube faces. Only the cut on B must then be removed. -/
theorem mean_fixed (b : Bool) (small : CutSmall p n R ε) (sub : B ⊆ cube n R)
    (hu : Prediction.unit F) (supp : Supported n B F) :
    (∫ φ, predict p b n R B F (boxField n (cube n R) φ) ∂(spins p b n R).toMeasure) ≤
      Mesh.value b (PinOrder.boxes p n R b) F + ε := by
  let η := fixedPins n R b
  let c := SubsetChart.chart sub p n η (fixed_admissible n R b)
  let G := signed b F ∘ boxField n B
  let pins := fun φ => localPins b n R B (boxField n (cube n R) φ)
  let V (φ : Spins n R) := ∫ x, G x ∂(cutPinned p n B (pins φ)).toMeasure
  have hg : Measurable G := (signed_meas b hu.1).comp (measurable_boxField n B)
  have bg (x) : |G x| ≤ 1 := signed_bound b hu _
  have hm : Measurable pins := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j.val ∈ cube n R
    · simp only [pins, localPins, ite_eq_left hj]
      exact ((measurable_pi_apply _).comp (measurable_boxField _ _)).div_const _
    · simp only [pins, localPins, ite_eq_right hj]
      exact measurable_const
  have eq := (c.replace (fun _ _ => Cut.bonds_symm n _ _) hg bg).1
  rw [Shifted.pin_eq] at eq
  have he : Mesh.value b (PinOrder.boxes p n R b) F =
      ∫ φ, V φ ∂(spins p b n R).toMeasure := by
    rw [← signed_expectation, ← pull_int p b n R _ (signed_meas b hu.1)]
    refine Eq.trans ?_ (eq.trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun φ =>
        restrict_supported sub (signed_supported b supp) φ)
    · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      have ep : c.pin (Split.right c.A φ) = pins φ := fixed_pin_eq sub p b φ
      exact congrArg (fun ζ => ∫ x, G x ∂(cutPinned p n B ζ).toMeasure) ep
  rw [he]
  refine integrate_le _ ((predict_meas p b n R B hu.1).comp (measurable_boxField _ _))
    (fun _ => predict_bound p b n R B hu _) ((BoxSampling.mean_measurable true p n B hg).comp hm)
    (fun _ => BoxSampling.bound _ bg) ?_
  filter_upwards [BoundaryCost.cut_support p n (cube n R) η] with φ hφ
  have h := small B sub (pins φ) (fixed_admits b B hφ) G hg bg
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem predict_read (room : Shifted.Room (cube n R) Q 0)
    (p : Parameters) (b : Bool) (B : Finset Site) (F : Field → ℝ) (φ : ↥Q → ℝ) :
    predict p b n R B F (boxField n Q φ) =
      predict p b n R B F (boxField n (cube n R) (BoxSampling.restrictSpins room φ)) := by
  have eq : localPins b n R B (boxField n Q φ) =
      localPins b n R B (boxField n (cube n R) (BoxSampling.restrictSpins room φ)) := by
    funext j
    by_cases hj : j.val ∈ cube n R
    · let i : ↥(cube n R) := ⟨j.val, hj⟩
      have he := CommonTrace.one_site_box (n := n) (Shifted.sites room i).val φ
      change boxField n Q φ (spinTest n (j.val + 0)) / mesh n ^ 3 =
        BoxSampling.restrictSpins room φ i at he
      rw [add_zero] at he
      simp only [localPins, ite_eq_left hj]
      rw [he, CommonTrace.one_site_box (n := n) ⟨j.val,hj⟩ (BoxSampling.restrictSpins room φ)]
    · simp [localPins, hj]
  rw [predict, predict, eq]

/-- Compare the signed predictor on a larger cut box to the same function
in the fixed cut box. No cost involving the larger box appears. -/
theorem mean_domination (p : Parameters) (b : Bool) (B : Finset Site)
    (room : Shifted.Room (cube n R) Q 0) (η : Pins Q)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F) :
    (∫ φ, predict p b n R B F (boxField n Q φ) ∂(cutPinned p n Q η).toMeasure) ≤
      ∫ φ, predict p b n R B F (boxField n (cube n R) φ) ∂(spins p b n R).toMeasure := by
  let G := predict p b n R B F ∘ boxField n (cube n R)
  have hg : Measurable G := (predict_meas p b n R B hu.1).comp (measurable_boxField _ _)
  have bg (x) : |G x| ≤ 1 := predict_bound p b n R B hu _
  simp_rw [predict_read room p b B F]
  refine (BoxSampling.replace_pinned room true p n η hg bg).trans_le ?_
  have hm := (BoxSampling.mean_measurable true p n (cube n R) hg).comp
    (BoxSampling.raw_measurable room)
  have hi := BoxSampling.bounded_int (cutPinned p n Q η).toMeasure hm (M := 1)
    (fun _ => BoxSampling.bound _ bg)
  refine (integral_mono_ae hi (integrable_const
    (∫ x, G x ∂(spins p b n R).toMeasure)) ?_).trans_eq (by simp [G])
  filter_upwards [BoundaryCost.cut_support p n Q η] with φ hφ
  have ord : Toward b (BoxSampling.rawPins room φ) (fixedPins n R b) :=
    toward_pi fun i => toward_extreme (hφ (Shifted.layer room i).val) b
  exact monotone_law (n := n) true p ord hg bg (predict_mono p b n R B hf hu)

theorem mean_core (b : Bool) (small : CutSmall p n R ε) (sub : B ⊆ cube n R)
    (room : Shifted.Room (cube n R) Q 0) (η : Pins Q) (hf : IncreasingCylinder F)
    (hu : Prediction.unit F) (supp : Supported n B F) :
    (∫ φ, predict p b n R B F (boxField n Q φ) ∂(cutPinned p n Q η).toMeasure) ≤
      Mesh.value b (PinOrder.boxes p n R b) F + ε :=
  (mean_domination p b B room η hf hu).trans (mean_fixed b small sub hu supp)

end Bounds

/-- Every core contained in Q_R, including one touching a face, fits with
its nearest neighbours in Q_L as soon as the integer radius increases. -/
theorem room (sub : B ⊆ cube n R) (hL : R < L) :
    Shifted.Room B (cube n L) 0 := by
  have hsub : cube n R ⊆ cube n L := Shifted.cube_mono hL.le
  constructor
  · intro x hx
    rw [add_zero]
    exact hsub (sub hx)
  · intro x hx
    rw [add_zero]
    by_cases hi : x ∈ cube n R
    · exact hsub hi
    have hm := SubsetChart.external sub hx hi
    refine Shifted.cube_mono (show R + 1 ≤ L from hL) (Shifted.cube_iff.mpr ?_)
    intro i
    have h := Shifted.face hm i
    have hp : 0 < (2 : ℤ) ^ (n + 1) := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

/-- Uniform over the larger cube and exterior test, with both signs.
These are the two finite inequalities before discarding the initial meshes. -/
theorem finite_bounds (p : Parameters) (b : Bool) (D : Set Space)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F)
    (supp : Supported n (core D R n) F) (small : CutSmall p n R δ)
    (hd : 0 ≤ δ) (hL : R < L) :
    (∀ H, Test01 (exterior D) H →
      (∫ x, pull n L (signed b F) x * pull n L H x ∂(spins p b n L).toMeasure) ≤
        (∫ x, pull n L (v p b D F R n) x * pull n L H x ∂(spins p b n L).toMeasure) + δ) ∧
    (∫ x, pull n L (v p b D F R n) x ∂(spins p b n L).toMeasure) ≤
      Mesh.value b (PinOrder.boxes p n R b) F + δ := by
  have sub := core_subset D R n
  exact ⟨fun _ hh => upper_core b small hd sub (fun _ hx => (mem_core.mp hx).2.1)
      (room sub hL) (fixedPins n L b) hf hu supp hh,
    mean_core b small sub (room (Finset.Subset.refl _) hL) (fixedPins n L b) hf hu supp⟩

/-- The threshold depends only on the fixed radius and the error budget.
In particular it does not depend on the growth rate of the enclosing box. -/
theorem uniform (spin : Inputs.SpinInequalities) (p : Parameters) (b : Bool) (D : Set Space)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F)
    (supp : ∀ᶠ n in atTop, Supported n (core D R n) F) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ L > R,
    (∀ H, Test01 (exterior D) H →
      (∫ x, pull n L (signed b F) x * pull n L H x ∂(spins p b n L).toMeasure) ≤
        (∫ x, pull n L (v p b D F R n) x * pull n L H x ∂(spins p b n L).toMeasure) + δ / 2) ∧
    (∫ x, pull n L (v p b D F R n) x ∂(spins p b n L).toMeasure) ≤
      Mesh.value b (PinOrder.boxes p n R b) F + δ := by
  filter_upwards [supp, cut_small p spin R (half_pos hd)] with n hn hs L hL
  have h := finite_bounds p b D hf hu hn hs (half_pos hd).le hL
  exact ⟨h.1, h.2.trans (add_le_add le_rfl (half_lt_self hd).le)⟩

variable {a r : ℕ → ℕ}

/-- The function f of `SoftOrder.Witness`, on the large cut box. -/
def f (p : Parameters) (b : Bool) (D : Set Space) (F : Field → ℝ)
    (R : ℕ) (a r : ℕ → ℕ) (i : ℕ) : Spins (a i) (r i) → ℝ :=
  pull (a i) (r i) (v p b D F R (a i))

theorem f_integrable (p : Parameters) (b : Bool) (D : Set Space) (hu : Prediction.unit F)
    (R : ℕ) (a r : ℕ → ℕ) (i : ℕ) :
    Integrable (f p b D F R a r i) (spins p b (a i) (r i)).toMeasure :=
  BoxSampling.bounded_int _ ((predict_meas p b (a i) R (core D R (a i)) hu.1).comp
    (measurable_boxField (a i) (cube (a i) (r i)))) (M := 1)
    (fun _ => predict_bound p b (a i) R _ hu _)

/-- The upper field of `SoftOrder.Witness` for the completion-independent predictor. -/
theorem upper (spin : Inputs.SpinInequalities) (p : Parameters) (b : Bool) (D : Set Space)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F)
    (supp : ∀ᶠ n in atTop, Supported n (core D R n) F) (hd : 0 < δ)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) :
    ∀ H, Test01 (exterior D) H → ∀ᶠ i in atTop,
      let μ := (spins p b (a i) (r i)).toMeasure
      (∫ x, pull (a i) (r i) (signed b F) x * pull (a i) (r i) H x ∂μ) ≤
        (∫ x, f p b D F R a r i x * pull (a i) (r i) H x ∂μ) + δ / 2 := by
  intro H hh
  filter_upwards [ha.eventually (uniform spin p b D hf hu supp hd),
    hr.eventually (eventually_gt_atTop R)] with i hi hi'
  exact (hi (r i) hi').1 H hh

/-- The mean field of `SoftOrder.Witness` with the same f. -/
theorem mean (spin : Inputs.SpinInequalities) (p : Parameters) (b : Bool) (D : Set Space)
    (hf : IncreasingCylinder F) (hu : Prediction.unit F)
    (supp : ∀ᶠ n in atTop, Supported n (core D R n) F) (hd : 0 < δ)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) :
    ∀ᶠ i in atTop, (∫ x, f p b D F R a r i x ∂(spins p b (a i) (r i)).toMeasure) ≤
      Mesh.value b (PinOrder.boxes p (a i) R b) F + δ := by
  filter_upwards [ha.eventually (uniform spin p b D hf hu supp hd),
    hr.eventually (eventually_gt_atTop R)] with i hi hi'
  exact (hi (r i) hi').2

section Ramps
variable {d : ℕ} {g : Fin d → Test}

/-- Compact support in the open set gives a positive distance from the
whole frontier, including when that frontier is unbounded. -/
theorem inside_test (hD : IsOpen D) {u : Test} (hu : u ∈ regionTests D)
    (hR : 0 < R) (huR : tsupport u ⊆ Metric.ball 0 (R : ℝ)) :
    ∀ᶠ n in atTop, ∀ x : Site, u (point n x) ≠ 0 → x ∈ core D R n := by
  obtain ⟨ε, he, hs⟩ := u.hasCompactSupport.isCompact.exists_thickening_subset_open hD hu
  have ht : Tendsto (fun n => 2 * mesh n) atTop (𝓝 0) := by
    simpa using Cut.mesh_small.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
  have hm := subset_tsupport u hx
  have hcube := huR hm
  rw [Metric.mem_ball, dist_zero_right] at hcube
  refine mem_core.mpr ⟨(mem_cube hR x).mpr hcube, hu hm, ?_⟩
  rintro ⟨z, hz, hd⟩
  have hzD := hs (Metric.mem_thickening_iff.mpr
    ⟨point n x, hm, by
      rw [dist_comm]
      exact (Surface.euclidean_compare (point n x) z).1.trans_lt (hd.trans_lt hn)⟩)
  exact hz.2 (by rwa [hD.interior_eq])

theorem ramp_supported (hD : Regular D) (hg : ∀ i, Orthants.Positive D (g i))
    (t : Fin d → ℝ) (k : ℕ) (hR : 0 < R)
    (hgR : ∀ i, tsupport (g i) ⊆ Metric.ball 0 (R : ℝ)) :
    ∀ᶠ n in atTop, Supported n (core D R n) (Ramp.cylinder g t k) := by
  filter_upwards [eventually_all.mpr
    (fun i => inside_test hD.1 (hg i).1 hR (hgR i))] with n hn
  intro X Y h
  exact congrArg (Ramp.product t k Finset.univ) (funext fun i => h _ (hn i))

theorem ramp_eventually (hD : Regular D) (hg : ∀ i, Orthants.Positive D (g i))
    (t : Fin d → ℝ) (k : ℕ) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, Supported n (core D R n) (Ramp.cylinder g t k) := by
  choose M hM using fun i => (g i).hasCompactSupport.isCompact.isBounded.subset_closedBall
    (0 : Space)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr (fun i =>
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (M i)))] with R hR hr
  exact ramp_supported hD hg t k hR (fun i => (hM i).trans (Metric.closedBall_subset_ball (hr i)))

/-- For any regular open set, both signed inequalities hold for all
sufficiently large fixed radii. No completion or trace input occurs. -/
theorem ramp_bounds (spin : Inputs.SpinInequalities) (p : Parameters) (b : Bool)
    (hD : Regular D) (hg : ∀ i, Orthants.Positive D (g i)) (t : Fin d → ℝ) (k : ℕ)
    (hd : 0 < δ) :
    ∀ᶠ R in atTop, ∀ (a r : ℕ → ℕ), Tendsto a atTop atTop → Tendsto r atTop atTop →
      let F := Ramp.cylinder g t k
      (∀ H, Test01 (exterior D) H → ∀ᶠ i in atTop,
        let μ := (spins p b (a i) (r i)).toMeasure
        (∫ x, pull (a i) (r i) (signed b F) x * pull (a i) (r i) H x ∂μ) ≤
          (∫ x, f p b D F R a r i x * pull (a i) (r i) H x ∂μ) + δ / 2) ∧
      (∀ᶠ i in atTop, (∫ x, f p b D F R a r i x ∂(spins p b (a i) (r i)).toMeasure) ≤
        Mesh.value b (PinOrder.boxes p (a i) R b) F + δ) := by
  have hf := Ramp.admissible_cylinder (fun i => (hg i).2) t k
  have hu : Prediction.unit (Ramp.cylinder g t k) := (Test01.ramp hg t k).basic
  filter_upwards [ramp_eventually hD hg t k] with R hs a r ha hr
  exact ⟨upper spin p b D hf hu hs hd ha hr, mean spin p b D hf hu hs hd ha hr⟩

end Ramps

end QuarticField.ExtremeScreen
end
