-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridPatch

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open Prediction CommonTrace SoftOrder PinOrder ExteriorTests
variable {p : Parameters} {D W : Set Space} {E : Domain} {s d : ℕ} {Q P : State}
  {f : ℕ → Test} {γ : TraceMap} {a r : ℕ → ℕ} {b : Bool} {j : Fin d → ℕ}
  {F : Field → ℝ} {R : ℕ} {v : ℕ → Field → ℝ} {δ : ℝ}

/-- The two extremal comparisons are entirely on finite cut boxes. -/
def OrderedAt (p : Parameters) (D : Set Space) (b : Bool) (F : Field → ℝ)
    (R : ℕ) (v : ℕ → Field → ℝ) : Prop :=
  ∀ a r : ℕ → ℕ, Tendsto a atTop atTop → Tendsto r atTop atTop → ∀ ε : ℝ, 0 < ε →
    (∀ H, Test01 (exterior D) H → ∀ᶠ i in atTop,
      paired (boxes p (a i) (r i) b) (signed b F) H ≤
      paired (boxes p (a i) (r i) b) (v (a i)) H + ε/2) ∧
    ∀ᶠ i in atTop, expectation (boxes p (a i) (r i) b) (v (a i)) ≤
      Mesh.value b (boxes p (a i) R b) F + ε

theorem integrable_pull (p : Parameters) (b : Bool) (n r : ℕ) {V : Field → ℝ}
    (hm : Measurable V) (hb : ∀ X, |V X| ≤ 1) :
    Integrable (pull n r V) (spins p b n r).toMeasure :=
  Integrable.of_bound (hm.comp (measurable_boxField _ _)).aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa [pull] using hb (boxField n _ x))

theorem paired_pull (p : Parameters) (b : Bool) (n r : ℕ) {U V : Field → ℝ}
    (hu : Measurable U) (hv : Measurable V) :
    (∫ x, pull n r U x * pull n r V x ∂(spins p b n r).toMeasure) =
      paired (boxes p n r b) U V :=
  pull_int p b n r _ (hu.mul hv)

def loss (V G : Field → ℝ) (X : Field) := (V X - G X)^2 / 4

theorem loss_unit {V G : Field → ℝ} (hv : ∀ X, |V X| ≤ 1) (hg : ∀ X, |G X| ≤ 1)
    (X : Field) : loss V G X ∈ Icc 0 1 := by
  have h := (abs_sub _ _).trans (add_le_add (hv X) (hg X))
  have hz := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hz
  unfold loss
  exact ⟨by positivity,by linarith⟩

theorem loss_expectation (P : State) (V G : Field → ℝ) :
    expectation P (loss V G) = (∫ X, (V X - G X)^2 ∂P.toMeasure) / 4 := by
  unfold expectation loss
  rw [integral_div]

theorem loss_transfer (h : PhaseInputs p) (he : Encloses W s) (b : Bool)
    (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a r : ℕ → ℕ, Tendsto a atTop atTop → Tendsto r atTop atTop →
      (∀ i, 0 < r i) → ∀ᶠ i in atTop, ∀ V G : Field → ℝ,
      Measurable[regionSigma W] V → Measurable[regionSigma W] G →
      (∀ X, |V X| ≤ 1) → (∀ X, |G X| ≤ 1) →
      (∫ X, (V X - G X)^2 ∂(torusState p (a i) s).toMeasure) ≤ ε →
      (∫ X, (V X - G X)^2 ∂(boxes p (a i) (r i) b).toMeasure) ≤ δ^2 := by
  obtain ⟨C,hC,hc⟩ := Recenter.paired_cut_field h.spin h.comparison he
  let ε := δ^2/(2*(C+1))
  have hε : 0 < ε := by unfold ε; positivity
  have heq : 2*(C+1)*ε = δ^2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,hε,fun a r ha hr hp => ?_⟩
  have hcut := hc _ _ _ (Mesh.cube_exhausts ha hr hp)
    (fun i => (is_box p (a i) (r i) b).mixture)
  filter_upwards [hcut (δ^2/8) (by positivity)] with i hi
  intro V G hv hg bv bg ht
  have hm : Measurable[regionSigma W] (loss V G) := by
    let : MeasurableSpace Field := regionSigma W
    exact ((hv.sub hg).pow_const 2).div_const _
  have hh := (hi _ hm (loss_unit bv bg)).1
  rw [loss_expectation,loss_expectation] at hh
  linarith only [mul_le_mul_of_nonneg_left ht hC,heq,hh,hε]

theorem witness (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hp : LocallyNormal p P) (hd : Regular D) (dense : ∀ S, DenseOnSurface S f)
    (hγ : SharpTrace D {P | LocallyNormal p P} γ)
    (carry : Carries D {P | LocallyNormal p P} f γ) (hs : Shared D E f j)
    {K : Set Space} (hk : IsCompact K) (hK : K ⊆ chart s) (room : frontier E.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (ho : IsOpen W)
    (hw : frontier E.val ⊆ W) (he : Encloses W s)
    (ha : Tendsto a atTop atTop) (hr : Tendsto r atTop atTop) (hr' : ∀ n, 0 < r n)
    (bulk : LocalWeak (sequence p a r b) P)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ 1)
    (hδ : 0 < δ) (hf : Measurable F) (hv : ∀ᶠ n in atTop, Measurable (v n) ∧ ∀ X, |v n X| ≤ 1)
    (err : ∀ᶠ i in atTop, (∫ X, (v (a i) X - g (lifted E s f j (a i) X))^2
      ∂(sequence p a r b i).toMeasure) ≤ δ^2)
    (ord : OrderedAt p D b F R v) : Nonempty (Witness p P b D γ F R δ) := by
  let G := fun X => g (fun i => γ X (j i))
  have hm : Measurable[traceSigma γ] G := by
    have ht : Measurable[traceSigma γ] γ := Measurable.of_comap_le le_rfl
    let : MeasurableSpace Field := traceSigma γ
    exact hg.measurable.comp (Measurable.of_eval fun i => (measurable_pi_apply _).comp ht)
  have hi : Integrable G P.toMeasure := Transition.TestBound.integrable
    ⟨hm.mono hγ.1.comap_le le_rfl,1,fun X => hb _⟩ _
  let J := fun n => g ∘ lifted E s f j n
  have hj (n) : Measurable (J n) := hg.measurable.comp (lifted_meas _ _ _ _ _)
  obtain ⟨h₁,h₂⟩ := ord a r ha hr δ hδ
  refine ⟨a,r,ha,hr,bulk,fun i => pull (a i) (r i) (v (a i)),
    fun i => pull (a i) (r i) (J (a i)),G,hm,hi,?_,?_,?_,?_⟩
  · intro H hH
    refine (joint h heat hp hd dense carry hs hk hK room small hq ho hw he ha hr hr' bulk
      hH hg hb).congr' (Eventually.of_forall fun i => ?_)
    exact (paired_pull p b _ _ (hj _) hH.basic.1).symm
  · filter_upwards [ha.eventually hv,err] with i hu hε
    let μ := (spins p b (a i) (r i)).toMeasure
    let A := fun X => (v (a i) X - J (a i) X)^2
    have mA : Measurable A := (hu.1.sub (hj _)).pow_const 2
    have bA (X) : |A X| ≤ 4 := by
      rw [show A X = (v (a i) X - J (a i) X)^2 from rfl,abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (hu.2 X) (show |J (a i) X| ≤ 1 from hb _))) 2).trans (by norm_num)
    have iA : Integrable (pull (a i) (r i) A) μ := Integrable.of_bound
      (mA.comp (measurable_boxField _ _)).aestronglyMeasurable 4
      (ae_of_all _ fun x => by simpa [pull] using bA (boxField (a i) (cube (a i) (r i)) x))
    exact ⟨integrable_pull p b _ _ hu.1 hu.2, integrable_pull p b _ _ (hj _) (fun _ => hb _),
      iA,(pull_int p b _ _ A mA).trans_le hε⟩
  · intro H hH
    have ms : Measurable (signed b F) := by cases b <;> simp [signed,hf,hf.neg]
    filter_upwards [ha.eventually hv,h₁ H hH] with i hu hb'
    dsimp only
    rw [paired_pull p b _ _ ms hH.basic.1,paired_pull p b _ _ hu.1 hH.basic.1]
    exact hb'
  · filter_upwards [ha.eventually hv,h₂] with i hu hl
    exact (pull_int p b _ _ _ hu.1).trans_le hl

end GridPatch

end QuarticField
end
