-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.WeightedCoordinates
public import QuarticField.DirectionBound
public import QuarticField.FibreVariance

@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace
namespace QuarticField.Surface.PinCoordinates

open PinGradient NoisyResponse WeightedCoordinates
open FibreVariance (weights pos)

variable {I : Type} {l : ℕ} {m : I → ℝ} (σ : Fin l ≃ Fixed m) (hm : ∀ i, 0 ≤ m i)

/-- Read the weighted pin values and extend by zero at every unobserved site. -/
def full : H l →ₗ[ℝ] (I → ℝ) where
  toFun x := extendPins σ (U (weights σ) (pos σ hm) x)
  map_add' x y := by
    funext i
    by_cases hi : m i ≠ 0 <;> simp [extendPins, hi, add_div]
  map_smul' a x := by
    funext i
    by_cases hi : m i ≠ 0 <;> simp [extendPins, hi, mul_div_assoc]

theorem full_pin (x : H l) (i : Fin l) :
    full σ hm x (σ i).val = U (weights σ) (pos σ hm) x i :=
  extendPins_apply σ _ i

theorem full_abs (x : H l) (i : I) :
    full σ hm (J x) i = |full σ hm x i| := by
  change extendPins σ (U _ (pos σ hm) (J x)) i = |extendPins σ (U _ (pos σ hm) x) i|
  by_cases hi : m i ≠ 0
  · simp only [extendPins, dite_eq_left hi, U_J]
  · simp [extendPins, hi]

/-- The test vector with prescribed sensitivity envelope on the pins. -/
def z (g : Fixed m → ℝ) : H l := (U (weights σ) (pos σ hm)).symm (g ∘ σ)

theorem full_z (g : Fixed m → ℝ) (i : Fixed m) : full σ hm (z σ hm g) i.val = g i := by
  obtain ⟨a, rfl⟩ := σ.surjective i
  rw [full_pin, z, LinearEquiv.apply_symm_apply]
  rfl

/-- The action is compressed in both indices before taking the Euclidean operator. -/
def B (K : I → I → ℝ) : H l →L[ℝ] H l :=
  actOp (weights σ) (fun i j => K (σ i).val (σ j).val)

variable [Fintype I]

theorem inner_full (x y : H l) :
    ⟪x,y⟫ = ∑ i, m i * full σ hm x i * full σ hm y i := by
  rw [← inner_U (pos σ hm), sum_onPins m (fun i => m i * full σ hm x i * full σ hm y i)
    (fun i hi => by simp [hi]), ← σ.sum_comp]
  simp only [full_pin, weights]

theorem square_full (x : H l) : square m (full σ hm x) = ‖x‖ ^ 2 :=
  (FibreVariance.sq_vec σ _).trans (square_U (pos σ hm) x)

/-- Rows are represented precisely where the observation mass is nonzero. -/
theorem action (K : I → I → ℝ) (x : H l) (i : I) (hi : m i ≠ 0) :
    full σ hm (B σ K x) i = act m K (full σ hm x) i := by
  suffices h : ∀ a : Fixed m,
      full σ hm (B σ K x) a.val = act m K (full σ hm x) a.val from h ⟨i,hi⟩
  intro a
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [full_pin, B, U_actOp]
  unfold act
  rw [sum_onPins m (fun j => m j * K (σ b).val j * full σ hm x j)
    (fun j hj => by simp [hj]), ← σ.sum_comp]
  simp only [full_pin, weights]

theorem represents (K : ℝ → I → I → ℝ) :
    DirectionBound.Represents m (full σ hm) (fun t => B σ (K t)) K :=
  ⟨inner_full σ hm, fun t _ => action σ hm (K t)⟩

theorem form_full (K : I → I → ℝ) (x : H l) :
    form m K (full σ hm x) = ⟪x, B σ K x⟫ :=
  (represents σ hm (fun _ => K)).form_eq one_pos x

theorem inner_B (K : I → I → ℝ) (x y : H l) :
    ⟪x, B σ K y⟫ = ∑ i, m i * full σ hm x i * act m K (full σ hm y) i := by
  rw [inner_full σ hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : m i = 0
  · simp [hi]
  · rw [action σ hm K y i hi]

/-- The Schur row in compressed coordinates equals the original weighted
row at that pin, even if there are unobserved sites in the other index. -/
theorem row_compressed (K : I → I → ℝ) (i : Fin l) :
    row (weights σ) (fun a b => K (σ a).val (σ b).val) i = row m K (σ i).val :=
  (FibreVariance.weighted_sum σ (K (σ i).val)).symm

/-- The noisy observable on the full spin space with a sensitivity
envelope specified only at the observed pins. Both row estimates and
the cutoff assumptions are restricted to these pins. -/
theorem testData {J : I → I → ℝ} {r w : I → ℝ} {L k M D : ℝ}
    {Q : H l →L[ℝ] H l} {g : Fixed m → ℝ} {f : (Fixed m → ℝ) → ℝ}
    (spin : Inputs.SpinInequalities) (hl : 0 < L)
    (sym : ∀ i j, J i j = J j i) (nn : ∀ i j, 0 ≤ J i j)
    (hk : 0 < k) (hM : 0 ≤ M)
    (hcomm : Commute Q (W (fun i => w (σ i).val)))
    (hw : ∀ i : Fixed m, 0 ≤ w i.val) (hs : ∀ i : Fixed m, g i ≠ 0 → w i.val = 1)
    (hr : ∀ i : Fixed m, row m (fun x y => k * penalized J r L m k x y) i.val ≤ 2)
    (hmoment : ∀ i : Fixed m, row m (second w (fun x y => k * penalized J r L m k x y))
      i.val ≤ M * k ^ (-(2/3 : ℝ)))
    (hb : ∀ x, |f x| ≤ D) (hf : CoordLip f (fun i => m i.val * g i)) (h : I → ℝ) :
    LocalizePredictor.TestData Q (W (fun i => w (σ i).val))
      (B σ (fun x y => k * penalized J r L m k x y)) WeightedCoordinates.J (z σ hm g)
      (fun x => NoisyResponse.e J h r L m k (full σ hm x) (onLayer m f))
      k (Real.sqrt (2*M)) M D := by
  let G := fun x y => k * penalized J r L m k x y
  let G' := fun i j => G (σ i).val (σ j).val
  have hsym (i j) : G' i j = G' j i :=
    congrArg (k * ·) (pair_symm J (Affine.move r m k) L (σ i).val (σ j).val)
  have hG (i j) : 0 ≤ G' i j := by
    have hc := posterior_cov J h r L m k 0 spin hl sym nn (σ i).val (σ j).val
    exact mul_nonneg hk.le (hc.1.trans hc.2)
  have major := WeightedCoordinates.of_schur (pos σ hm) hcomm hk hM hsym
    (fun i => (row_compressed σ G i).trans_le (hr (σ i)))
    (fun i => (row_compressed σ (second w G) i).trans_le (hmoment (σ i)))
    (fun _ => G') (fun _ _ i j => (abs_of_nonneg (hG i j)).le)
  have support : W (fun i => w (σ i).val) (z σ hm g) = z σ hm g :=
    W_support (pos σ hm) (b := g ∘ σ) (fun i => hs (σ i))
  have lip : CoordLip f (fun i => m i.val * full σ hm (z σ hm g) i.val) := by
    simpa only [full_z] using hf
  refine ⟨hk, major, norm_J, W_J (fun i => hw (σ i)), W_symmetric _, support, ?_, ?_⟩
  · intro x
    exact e_bounded J h r L m k (full σ hm x) hl (fun _ => hb _)
  · exact DirectionBound.pins_test_direction (r := r) spin hl sym nn hk hm (full σ hm)
      WeightedCoordinates.J (B σ G) (z σ hm g) (full_abs σ hm) (inner_B σ hm G _) hb lip h

end QuarticField.Surface.PinCoordinates
end
