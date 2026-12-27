-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridDynamics
public import QuarticField.FixedPinsResponse

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace QuarticField.GridTestData

open Surface GridSurface PinGradient GridCutBounds GridDynamics
open Surface.NormalProjection (E Q ι P)
open FibreVariance (weights)

section Observable
variable {S : Set Space} {s n l : ℕ}

/-- The envelope is specified only on pins and vanishes outside the test cube. -/
def envelope (R : ℕ) (C : ℝ) (i : Fixed (masses S s n)) : ℝ :=
  if Critical.coord i.val ∈ cube n R then C else 0

def g (σ : Fin l ≃ Fixed (masses S s n)) (R : ℕ) (C : ℝ) : E l :=
  PinCoordinates.z σ (masses_nonneg S s n) (envelope R C)

def major (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n)) : E l →L[ℝ] E l :=
  PinCoordinates.B σ (fun i j => k * torusPair p (masses S s n) k i j)

/-- The external field is in the counting units of the grid Gibbs action. -/
def observable (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n))
    (f : (Fixed (masses S s n) → ℝ) → ℝ) (x : E l) : ℝ :=
  NoisyResponse.e (interaction n adj) (fun _ => mesh n ^ 3 * p.field)
    (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) (masses S s n) k
    (GridDynamics.readPins σ x) (NoisyResponse.onLayer (masses S s n) f)

theorem norm_g (σ : Fin l ≃ Fixed (masses S s n)) (R : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (mass : ∑ i, masses S s n i = (surfaceMeasure S).real univ) :
    ‖g σ R C‖ ≤ C * Real.sqrt ((surfaceMeasure S).real univ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, ← mass, mul_comm (C ^ 2),
    ← PinCoordinates.square_full σ (masses_nonneg S s n), Finset.sum_mul]
  unfold square
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : masses S s n i = 0
  · simp [hi]
  let a : Fixed (masses S s n) := ⟨i, hi⟩
  apply mul_le_mul_of_nonneg_left _ (masses_nonneg S s n i)
  have eq : GridDynamics.readPins σ (g σ R C) i = envelope R C a :=
    PinCoordinates.full_z σ (masses_nonneg S s n) (envelope R C) a
  change (GridDynamics.readPins σ (g σ R C) i) ^ 2 ≤ C ^ 2
  rw [eq, envelope]
  split
  · exact le_rfl
  · simpa using sq_nonneg C

end Observable

variable {D : Set Space} {hD : BoundedDomain D} {s n R l : ℕ}
  {p : Parameters} {c L U A b η c₀ M k C : ℝ}
  {N : SurfaceNet (frontier D) (η/(20*k)) c₀}

/-- The full mask restricted to the enumerated pins is exactly the
diagonal operator used by the normalized grid dynamics. -/
theorem cutoff_eq (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (R : ℕ) (σ : Fin l ≃ Fixed (masses (frontier D) s n)) :
    WeightedCoordinates.W (fun i => mask hD N R (σ i).val) = cutoff hD N R σ := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [WeightedCoordinates.W_apply, mask_pin, cutoff, NormalProjection.W_apply]

variable (data : AtMesh p hD s n R c L U A b η c₀ M k N)
  (σ : Fin l ≃ Fixed (masses (frontier D) s n))
  {f : (Fixed (masses (frontier D) s n) → ℝ) → ℝ}

include data

/-- Dropping every patch outside the retained set preserves the cutoff
of the embedded vector. -/
theorem retains :
    LocalizePredictor.Retains (ι (weights σ) (patchRows hD N σ))
      (cutoff hD N R σ) (P (NetCutoff.retained R N)) := by
  apply NormalProjection.retains
  intro i hi j hj
  exact data.zero i hi (σ j) hj

/-- The actual posterior observable, with the pin cost on the test cube.
The constants in the two commutator bounds come directly from AtMesh. -/
theorem testData (spin : Inputs.SpinInequalities)
    (hf : CoordLip f (FixedPinsResponse.pinCost (cube n R) (masses (frontier D) s n) C))
    (hb : ∀ x, |f x| ≤ 1) :
    LocalizePredictor.TestData (Q (weights σ) (patchRows hD N σ)) (cutoff hD N R σ)
      (major p k σ) WeightedCoordinates.J (g σ R C) (observable p k σ f)
      k (Real.sqrt (2*M)) M 1 := by
  have lip : CoordLip f (fun i => masses (frontier D) s n i.val * envelope R C i) := by
    convert hf using 1
    funext i
    by_cases hi : Critical.coord i.val ∈ cube n R <;>
      simp [envelope, FixedPinsResponse.pinCost, hi, mul_comm]
  have comm := cutoff_commutes data σ
  rw [← cutoff_eq] at comm ⊢
  refine PinCoordinates.testData σ (masses_nonneg (frontier D) s n)
    (J := interaction n adj) (r := fun _ => diagonal p n) (L := p.coupling * mesh n ^ 3)
    (w := mask hD N R) (g := envelope R C) spin
    (mul_pos p.positive (pow_pos (mesh_pos n) _)) (Cut.bonds_symm n) (Cut.bonds_nonneg n)
    (zero_lt_one.trans_le data.one_le_k) data.moment_nonneg comm ?_ ?_ ?_
    (fun i => mask_moment data i.val i.property) hb lip (fun _ => mesh n ^ 3 * p.field)
  · intro i
    rw [mask_pin]
    exact (data.cutoff_unit i).1
  · intro i hi
    rw [mask_pin]
    apply data.one
    by_contra hout
    exact hi (ite_eq_right hout)
  · intro i
    exact (NoisyResponse.row_onPins (masses (frontier D) s n)
      (fun u v => k * torusPair p (masses (frontier D) s n) k u v) i).trans_le
      (data.scaled i).1

/-- Supply the test, its uniform norm bound, the isometric embedding and
the retained-coordinate projection on the very same mesh. -/
theorem grid_test_data (spin : Inputs.SpinInequalities) (hC : 0 ≤ C)
    (mass : ∑ i, masses (frontier D) s n i = (surfaceMeasure (frontier D)).real univ)
    (hf : CoordLip f (FixedPinsResponse.pinCost (cube n R) (masses (frontier D) s n) C))
    (hb : ∀ x, |f x| ≤ 1) :
    LocalizePredictor.TestData (Q (weights σ) (patchRows hD N σ)) (cutoff hD N R σ)
      (major p k σ) WeightedCoordinates.J (g σ R C) (observable p k σ f)
      k (Real.sqrt (2*M)) M 1 ∧
    ‖g σ R C‖ ≤ C * Real.sqrt ((surfaceMeasure (frontier D)).real univ) ∧
    Isometry (ι (weights σ) (patchRows hD N σ)) ∧
    LocalizePredictor.Retains (ι (weights σ) (patchRows hD N σ))
      (cutoff hD N R σ) (P (NetCutoff.retained R N)) :=
  ⟨testData data σ spin hf hb, norm_g σ R hC mass, GridDynamics.isometry data σ,
    retains data σ⟩

end QuarticField.GridTestData
end
