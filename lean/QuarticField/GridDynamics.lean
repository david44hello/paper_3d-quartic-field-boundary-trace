-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PinCoordinates
public import QuarticField.NormalProjection
public import QuarticField.SynchronousFibre
public import QuarticField.GridCutBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace Topology
namespace QuarticField.GridDynamics
open Surface Surface.SynchronousFibre GridSurface PinGradient GridCutBounds
open Surface.NormalProjection (E Q V π ι W)
open FibreVariance (weights rows pos)

section Reindex
variable {I : Type} {l q : ℕ} {m : I → ℝ} (σ : Fin l ≃ Fixed m)
  (hm : ∀ i, 0 ≤ m i) {f : Fin q → Fixed m → ℝ}

/-- The square mass used by the normalized projection is unchanged under
the enumeration of the pins. -/
theorem variance_eq [Fintype I] (f : Fin q → Fixed m → ℝ) (i : Fin q) :
    V (weights σ) (rows σ f) i = ∑ x : Fixed m, m x.val * f i x ^ 2 :=
  σ.sum_comp (fun x => m x.val * f i x ^ 2)

/-- The square root in the normalized row cancels the reciprocal square
root in the full weighted coordinates. -/
theorem range_fibre [Fintype I] (hv : ∀ i, 0 < V (weights σ) (rows σ f) i)
    (hd : ∀ i j, i ≠ j → ∀ x, rows σ f i x * rows σ f j x = 0)
    (x : E l) (hx : Q (weights σ) (rows σ f) x = x) :
    SoftHessian.Fibre m f (PinCoordinates.full σ hm x) := by
  have hz := (NormalProjection.Q_fixed_iff (pos σ hm) hv hd x).mp hx
  intro i
  rw [← σ.sum_comp]
  refine Eq.trans ?_ ((NormalProjection.π_zero_iff hv x).mp hz i)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PinCoordinates.full_pin, WeightedCoordinates.U_apply]
  change weights σ j * rows σ f i j * (x j / Real.sqrt (weights σ j)) = _
  have hp := Real.sqrt_pos.mpr (pos σ hm j)
  rw [← mul_div_assoc, div_eq_iff hp.ne']
  calc
    _ = (Real.sqrt (weights σ j))^2 * rows σ f i j * x j := by
      rw [Real.sq_sqrt (pos σ hm j).le]
    _ = _ := by ring

end Reindex

section Operators
variable {S : Set Space} {s n l : ℕ}

/-- Read the normalized Euclidean coordinates as a field on the full grid,
with zero extension beyond the support of the actual split masses. -/
abbrev readPins (σ : Fin l ≃ Fixed (masses S s n)) :=
  PinCoordinates.full σ (masses_nonneg S s n)

/-- The normalized posterior score as a vector of Euclidean coordinates.
The external field h is in the counting-measure units of the action. -/
def score (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n))
    (h : Torus n s → ℝ) (x : E l) : E l :=
  PinCoordinates.z σ (masses_nonneg S s n) fun i =>
    DirectionBound.drift (interaction n adj) h (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) (masses S s n) k (readPins σ x) i.val

/-- Compress k times the segment average of the posterior covariance
to the pin coordinates in the same enumeration as the score. -/
def average (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n))
    (h : Torus n s → ℝ) (x y : E l) : E l →L[ℝ] E l :=
  PinCoordinates.B σ (DirectionBound.lineKernel (interaction n adj) h
    (fun _ => diagonal p n) (p.coupling * mesh n ^ 3) (masses S s n) k
    (readPins σ y) (readPins σ (x-y)))

theorem realizes (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n))
    (h : Torus n s → ℝ) :
    Realizes (interaction n adj) h (fun _ => diagonal p n) (masses S s n)
      (p.coupling * mesh n ^ 3) k (readPins σ) (average p k σ h) := by
  intro x y
  exact PinCoordinates.represents σ (masses_nonneg S s n) (fun _ =>
    DirectionBound.lineKernel (interaction n adj) h (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) (masses S s n) k (readPins σ y) (readPins σ (x-y)))

theorem increments (p : Parameters) (k : ℝ) (σ : Fin l ≃ Fixed (masses S s n))
    (h : Torus n s → ℝ) :
    Increments (score p k σ h) (average p k σ h) := by
  refine (realizes p k σ h).increments (mul_pos p.positive (pow_pos (mesh_pos n) _)) ?_
  intro x i hi
  exact PinCoordinates.full_z σ (masses_nonneg S s n)
    (fun j => DirectionBound.drift (interaction n adj) h (fun _ => diagonal p n)
      (p.coupling * mesh n ^ 3) (masses S s n) k (readPins σ x) j.val) ⟨i,hi⟩

end Operators

variable {D : Set Space} {hD : BoundedDomain D} {s n R l : ℕ}
  {p : Parameters} {c L U A b η c₀ M k : ℝ}
  {N : SurfaceNet (frontier D) (η/(20*k)) c₀}

abbrev patchRows (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (σ : Fin l ≃ Fixed (masses (frontier D) s n)) :=
  rows σ (NetCover.bump (frontier_compact hD) N s n)

variable (data : AtMesh p hD s n R c L U A b η c₀ M k N)
  (σ : Fin l ≃ Fixed (masses (frontier D) s n))

include data

theorem row_data (spin : Inputs.SpinInequalities) :
    Rows (interaction n adj) (fun _ => diagonal p n) (masses (frontier D) s n)
      (p.coupling * mesh n ^ 3) k A :=
  ⟨spin,mul_pos p.positive (pow_pos (mesh_pos n) _),Cut.bonds_symm n,Cut.bonds_nonneg n,
    zero_lt_one.trans_le data.one_le_k,data.layer.nonneg,fun i hi => (data.rows i hi).1,
    data.large⟩

theorem patch_variance (i : Fin N.d) :
    0 < V (weights σ) (patchRows hD N σ) i := by
  rw [patchRows, variance_eq]
  exact data.square_pos i

theorem patch_disjoint (i j : Fin N.d) (hne : i ≠ j) (x : Fin l) :
    patchRows hD N σ i x * patchRows hD N σ j x = 0 :=
  data.disjoint i j hne (σ x)

theorem isometry :
    Isometry (ι (weights σ) (patchRows hD N σ)) :=
  NormalProjection.isometry_ι (pos σ data.layer.nonneg)
    (patch_variance data σ) (patch_disjoint data σ)

/-- All projection and fibre fields come from the actual normalized
bump rows. The two strict inequalities are supplied by grid_cut_bounds. -/
theorem patch_fibre (ha : 0 < a c₀ η) (hd : 0 < d b η) :
    PatchFibre (interaction n adj) (fun _ => diagonal p n) (masses (frontier D) s n)
      (p.coupling * mesh n ^ 3) k A (a c₀ η) (d b η) (readPins σ)
      (Q (weights σ) (patchRows hD N σ)) (NetCover.bump (frontier_compact hD) N s n) := by
  have hv := patch_variance data σ
  have hdis := patch_disjoint data σ
  exact ⟨NormalProjection.Q_project (pos σ data.layer.nonneg) hv hdis,
    NormalProjection.Q_symmetric _ _, range_fibre σ data.layer.nonneg hv hdis,
    data.cover,ha,hd,data.gain⟩

/-- Global bounds for the score and for its projection at every base
point. Both constants are uniform in the external field. -/
theorem dynamics (spin : Inputs.SpinInequalities)
    (ha : 0 < a c₀ η) (hd : 0 < d b η) (h : Torus n s → ℝ) :
    let P := Q (weights σ) (patchRows hD N σ)
    let G := score p k σ h
    LipschitzWith 3 G ∧ ∀ z : E l,
      0 < d b η * a c₀ η / 8 ∧ (∀ u, P (projected P G z u) = projected P G z u) ∧
      LipschitzWith 3 (projected P G z) ∧
      ∀ u v, P u = u → P v = v →
        ⟪u-v,projected P G z u - projected P G z v⟫ ≤
          -(d b η * a c₀ η / 8 * ‖u-v‖ ^ 2) := by
  have rep := realizes p k σ h
  have inc := increments p k σ h
  have hr := row_data data spin
  exact ⟨rep.lipschitz hr inc, langevin_bounds rep hr inc (patch_fibre data σ ha hd)⟩

omit data in
/-- The mask on the full grid. The operator uses only pin values. -/
def mask (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (R : ℕ) (i : Torus n s) : ℝ :=
  if hi : masses (frontier D) s n i ≠ 0 then
    NetCutoff.w R (frontier_compact hD) N ⟨i,hi⟩ else 0

omit data in
abbrev cutoff (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (R : ℕ) (σ : Fin l ≃ Fixed (masses (frontier D) s n)) :=
  W (fun j => NetCutoff.w R (frontier_compact hD) N (σ j))

omit data in
theorem mask_pin (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (R : ℕ) (i : Fixed (masses (frontier D) s n)) :
    mask hD N R i.val = NetCutoff.w R (frontier_compact hD) N i := by
  simp only [mask, dite_eq_left i.property]

omit data in
theorem cutoff_action (hD : BoundedDomain D) (N : SurfaceNet (frontier D) (η/(20*k)) c₀)
    (R : ℕ) (σ : Fin l ≃ Fixed (masses (frontier D) s n)) (x : E l)
    (i : Torus n s) (hi : masses (frontier D) s n i ≠ 0) :
    readPins σ (cutoff hD N R σ x) i = mask hD N R i * readPins σ x i := by
  suffices ∀ u : Fixed (masses (frontier D) s n),
      readPins σ (cutoff hD N R σ x) u.val = mask hD N R u.val * readPins σ x u.val from
    this ⟨i,hi⟩
  intro u
  obtain ⟨j,rfl⟩ := σ.surjective u
  rw [mask_pin, readPins, PinCoordinates.full_pin, PinCoordinates.full_pin,
    WeightedCoordinates.U_apply, WeightedCoordinates.U_apply, cutoff, NormalProjection.W_apply,
    mul_div_assoc]

theorem cutoff_commutes :
    Commute (Q (weights σ) (patchRows hD N σ)) (cutoff hD N R σ) := by
  apply NormalProjection.commute
  intro i j j' hj hj'
  exact (data.constant i (σ j) hj).trans (data.constant i (σ j') hj').symm

theorem mask_moment :
    let m := masses (frontier D) s n
    ∀ i, m i ≠ 0 → row m (Surface.second (mask hD N R)
      (fun u v => k * torusPair p m k u v)) i ≤ M * k ^ (-(2/3 : ℝ)) := by
  intro m i hi
  let H := fun u v => k * torusPair p m k u v
  have he : NoisyResponse.onPairs m (Surface.second (mask hD N R) H) =
      Surface.second (NetCutoff.w R (frontier_compact hD) N) (NoisyResponse.onPairs m H) := by
    funext x y
    simp only [NoisyResponse.onPairs, Surface.second, mask_pin]
  exact (NoisyResponse.row_onPins m _ ⟨i,hi⟩).trans_le
    (by rw [he]; exact (data.scaled ⟨i,hi⟩).2)

/-- For the normalized projection and weighted Gibbs score, use paired
trajectories with the specified difference equation and equilibrium limits. -/
theorem synchronous_of_trajectories (spin : Inputs.SpinInequalities)
    (ha : 0 < a c₀ η) (hd : 0 < d b η) (h : Torus n s → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {law : E N.d → Measure (E l)}
    (paths : Trajectories μ law (ι (weights σ) (patchRows hD N σ))
      (Q (weights σ) (patchRows hD N σ)) (score p k σ h)) :
    LocalizePredictor.Synchronous μ law (ι (weights σ) (patchRows hD N σ))
      (Q (weights σ) (patchRows hD N σ)) (cutoff hD N R σ)
      (d b η * a c₀ η / 8) k (Real.sqrt (2*M)) M :=
  synchronous (realizes p k σ h) (row_data data spin) (increments p k σ h)
    (patch_fibre data σ ha hd) (cutoff_commutes data σ) (cutoff_action hD N R σ)
    data.moment_nonneg (mask_moment data) paths

end QuarticField.GridDynamics
end
