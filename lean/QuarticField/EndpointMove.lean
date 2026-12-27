-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Exhaustion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace EndpointMove
open ReferenceSymmetry

variable {B D : Finset Site} {d : Site}

/-- The convention for translateTest moves a point mass at x to x - z. -/
def moved (B : Finset Site) (d : Site) : Finset Site := B.image (· - d)

theorem mem_moved (B : Finset Site) (d x : Site) :
    x ∈ moved B d ↔ x + d ∈ B := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rwa [sub_add_cancel]
  · exact fun hx => Finset.mem_image.mpr ⟨x+d,hx,add_sub_cancel_right x d⟩

def sites (h : ∀ x, x ∈ D ↔ x + d ∈ B) : ↥D ≃ ↥B where
  toFun x := ⟨x.val+d,(h _).mp x.property⟩
  invFun y := ⟨y.val-d,(h _).mpr (by rw [sub_add_cancel]; exact y.property)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val d)
  right_inv y := Subtype.ext (sub_add_cancel y.val d)

theorem exterior_iff (h : ∀ x, x ∈ D ↔ x + d ∈ B) (y : Site) :
    y ∈ exteriorSites D ↔ y + d ∈ exteriorSites B := by
  constructor
  · intro hy
    obtain ⟨x,hx,ha⟩ := TorusChart.exterior_neighbor hy
    exact Shifted.boundary ((h x).mp hx) (mt (h y).mpr (Finset.mem_sdiff.mp hy).2)
      (Shifted.adjacent.mp ha)
  · intro hy
    obtain ⟨x,hx,ha⟩ := TorusChart.exterior_neighbor hy
    refine Shifted.boundary ((h (x-d)).mpr (by rwa [sub_add_cancel]))
      (mt (h y).mp (Finset.mem_sdiff.mp hy).2) ?_
    exact (Shifted.adjacent (d := d)).mpr (by rwa [sub_add_cancel])

/-- Translating the exterior layer along with the free sites preserves
the source term from constant pins at either sign. -/
theorem source (h : ∀ x, x ∈ D ↔ x + d ∈ B) (p : Parameters) (n : ℕ) (c : ℝ)
    (i : ↥D) :
    PinOrder.source p n B (fun _ => c) (sites h i) =
      PinOrder.source p n D (fun _ => c) i := by
  unfold PinOrder.source
  rw [← (sites (exterior_iff h)).sum_comp
    (fun y => interaction n adj (sites h i).val y.val * c)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (· * c) (Shifted.bond n i.val j.val d))

theorem translated_boxField (h : ∀ x, x ∈ D ↔ x + d ∈ B) (n : ℕ) (φ : ↥D → ℝ) :
    translateField (point n d)
        (boxField n B (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sites h) φ)) =
      boxField n D φ := by
  let ψ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sites h) φ
  funext f
  change mesh n ^ 3 * (∑ x : ↥B, f (point n x.val + -point n d) * ψ x) = _
  rw [← (sites h).sum_comp (fun x => f (point n x.val + -point n d) * ψ x)]
  refine congrArg (mesh n ^ 3 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have he : ψ (sites h i) = φ i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (sites h) φ i
  rw [he,show (sites h i).val = i.val + d from rfl,Recenter.add,add_neg_cancel_right]

open Buffered in
theorem translated_integral (h : ∀ x, x ∈ D ↔ x + d ∈ B) (p : Parameters) (n : ℕ)
    (c : ℝ) (F : Field → ℝ) :
    (∫ φ, F (translateField (point n d) (boxField n B φ))
      ∂(pinned p n B (fun _ => c)).toMeasure) =
    ∫ φ, F (boxField n D φ) ∂(pinned p n D (fun _ => c)).toMeasure := by
  refine (Reindex.integral (sites h) (J := Cut.freeBonds n D) (K := Cut.freeBonds n B)
    (h := PinOrder.source p n D (fun _ => c)) (g := PinOrder.source p n B (fun _ => c))
    (r := quad p n ↥D) (s := quad p n ↥B) (l := quartic p n ↥D) (m := quartic p n ↥B)
    (fun i j => Shifted.bond n i.val j.val d) (source h p n c) (fun _ => rfl)
    (fun _ => rfl) (qpos p n) (fun φ => F (translateField (point n d) (boxField n B φ)))).trans ?_
  exact integral_congr_ae (ae_of_all _ fun φ => congrArg F (translated_boxField h n φ))

/-- A mesh translation takes the uncut fixed box exactly to the
deterministic law with the same constant pins on the moved cube. -/
theorem moved_mixture (p : Parameters) (n R : ℕ) (b : Bool) (d : Site) :
    Mixture p n (moved (cube n R) d)
      ((fixedBox p n R b).map (translateField (point n d))) := by
  let D := moved (cube n R) d
  let c := if b then (mesh n)⁻¹ else -(mesh n)⁻¹
  have ha : |c| ≤ (mesh n)⁻¹ := by
    unfold c
    cases b <;> simp [abs_of_pos (mesh_pos n)]
  have he : (fixedBox p n R b).map (translateField (point n d)) =
      pinnedField p n D (fun _ => c) := by
    refine eq_of_tests fun I g _ => ?_
    have hm := measurable_test I g
    have ht := measurable_translateField (point n d)
    rw [map_expectation _ ht hm]
    unfold fixedBox pinnedField expectation
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_boxField _ _).aemeasurable (hm.comp ht).aestronglyMeasurable,
      integral_map (measurable_boxField _ _).aemeasurable hm.aestronglyMeasurable]
    exact translated_integral (mem_moved (cube n R) d) p n c (test I g)
  rw [he]
  exact deterministic_mixture p n D (fun _ => c) (fun _ => ha)

/-- Moving cubes with the same physical displacement at every mesh
preserves exhaustion. The centers of the new cubes are all -z. -/
theorem moved_exhausts {n r : ℕ → ℕ} {u : ℕ → Site} {z : Space}
    (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop atTop)
    (hp : ∀ j, 0 < r j) (hu : ∀ j, point (n j) (u j) = z) :
    Exhausts n (fun j => moved (cube (n j) (r j)) (u j)) := by
  have mem (j : ℕ) (x : Site) : x ∈ moved (cube (n j) (r j)) (u j) ↔
      ‖point (n j) x + z‖ < r j := by
    rw [mem_moved,mem_cube (hp j),Recenter.add,hu]
  refine ⟨hn,fun j => ⟨-z,r j,by exact_mod_cast hp j,fun x => ?_⟩,?_⟩
  · rw [sub_neg_eq_add,mem]
  · intro M
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hr).eventually
      (eventually_gt_atTop (M + ‖z‖))] with j hj
    intro x hx
    exact (mem j x).mpr ((norm_add_le _ _).trans_lt ((add_le_add hx le_rfl).trans_lt hj))

theorem cancel (P : State) (z : Space) :
    (P.map (translateField (-z))).map (translateField z) = P := by
  have he : translateField z ∘ translateField (-z) = id := by
    funext X f
    change X (translateTest (-z) (translateTest z f)) = X f
    congr 1
    ext x
    change f (x + - -z + -z) = f x
    rw [neg_neg,add_neg_cancel_right]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_translateField _) (measurable_translateField _),he,Measure.map_id]

theorem translate_below {P Q : State} (h : Below P Q) (z : Space) :
    Below (P.map (translateField z)) (Q.map (translateField z)) := by
  refine Below.iff_expectation.mpr fun F hf => ?_
  have hm := PinOrder.meas hf
  rw [map_expectation _ (measurable_translateField z) hm,
    map_expectation _ (measurable_translateField z) hm]
  apply Below.iff_expectation.mp h
  obtain ⟨n,f,g,hf,hg,hs,hb,rfl⟩ := hf
  exact ⟨n,fun i => translateTest z (f i),g,fun i x => hf i (x + -z),hg,hs,hb,rfl⟩

/-- Identify a cluster point of the translated sequence by testing only
finitely many coordinates. Its Sobolev realization comes from compactness. -/
theorem identify {P : ℕ → State} {Q T : State} {z : Space}
    (hw : LocalWeak P Q) (ht : LocalWeak (fun j => (P j).map (translateField z)) T) :
    Q.map (translateField z) = T := by
  refine eq_of_tests fun I g hg => ?_
  have hm := measurable_translateField z
  rw [map_expectation _ hm (measurable_test I g)]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hw.2.2 _ (composed hm (fun f => SmearLimit.local_eval (translateTest z f)) hg))
    (ht.2.2 _ (test_observable hg))
    (Eventually.of_forall fun j => (map_expectation (P j) hm (measurable_test I g)).symm)

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- Discard an initial segment to ensure positive radii and exact lattice
representatives of the given dyadic vector on all remaining meshes. -/
theorem translated_dlr (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    {b : Bool} {Q : State} (hw : LocalWeak (fun R => fixedBox p (a R) R b) Q)
    (k : ℕ) (d : Site) : DLR p K (Q.map (translateField (point k d))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.eventually (eventually_ge_atTop k))
  let r := fun j : ℕ => j + (N+1)
  let n := a ∘ r
  have hr : Tendsto r atTop atTop := tendsto_add_atTop_nat _
  have hp (j) : 0 < r j := by unfold r; omega
  have hk (j) : k ≤ n j := hN (r j) (by unfold r; omega)
  choose u hu using fun j => refine_point (hk j) d
  let B := fun j => moved (cube (n j) (r j)) (u j)
  let P := fun j => (fixedBox p (n j) (r j) b).map (translateField (point k d))
  have hx : Exhausts n B := moved_exhausts (ha.comp hr) hr hp hu
  have hpins (j) : Mixture p (n j) (B j) (P j) := by
    unfold P
    rw [← hu j]
    exact moved_mixture p (n j) (r j) b (u j)
  obtain ⟨T,σ,hσ,ht⟩ := Patch.mixtures spin fixed common.references hx hpins
  have eq : Q.map (translateField (point k d)) = T :=
    identify (hw.subseq (hr.comp hσ.tendsto_atTop)) ht
  have he : Exhausts (n ∘ σ) (B ∘ σ) :=
    ⟨hx.1.comp hσ.tendsto_atTop,fun _ => hx.2.1 _,fun R => hσ.tendsto_atTop.eventually (hx.2.2 R)⟩
  have hbox : BoxLimit p T := ⟨n ∘ σ,B ∘ σ,P ∘ σ,he,fun _ => hpins _,ht⟩
  rw [eq]
  exact hbox.dlr (uniform_densities spin fixed) common

/-- The order bounds in the inverse direction give the missing inequalities
after translating back. Only the two endpoint laws need to be moved. -/
theorem ordered (he : Endpoints p K lo hi) {z : Space}
    (hz : DLR p K (lo.map (translateField z)) ∧ DLR p K (hi.map (translateField z)))
    (hn : DLR p K (lo.map (translateField (-z))) ∧ DLR p K (hi.map (translateField (-z)))) :
    lo.map (translateField z) = lo ∧ hi.map (translateField z) = hi := by
  have hl := translate_below (he.2.2 _ hn.1).1 z
  have hh := translate_below (he.2.2 _ hn.2).2 z
  rw [cancel] at hl hh
  exact ⟨Orthants.antisymm hz.1.1.1 he.1.1.1 hl (he.2.2 _ hz.1).1,
    Orthants.antisymm hz.2.1.1 he.2.1.1.1 (he.2.2 _ hz.2).2 hh⟩

end EndpointMove

/-- Proposition 8.1. Both ordered endpoints are invariant under every
translation, using the uncut half of their common-mesh approximation. -/
theorem Endpoints.invariant {p : Parameters} {K : Specification} {lo hi : State}
    (he : Endpoints p K lo hi) (ap : ExtremalApprox p lo hi)
    (spin : Inputs.SpinInequalities) (fixed : Comparison.FixedDistance p)
    (common : CommonLaws p K) : Invariant lo ∧ Invariant hi := by
  obtain ⟨_,_,⟨a,ha,_,_,hl,hh⟩,_⟩ := ap
  have move (k : ℕ) (d : Site) :
      DLR p K (lo.map (translateField (point k d))) ∧
      DLR p K (hi.map (translateField (point k d))) :=
    ⟨EndpointMove.translated_dlr spin fixed common ha.tendsto_atTop hl k d,
      EndpointMove.translated_dlr spin fixed common ha.tendsto_atTop hh k d⟩
  have dyadic (k : ℕ) (d : Site) :
      lo.map (translateField (point k d)) = lo ∧ hi.map (translateField (point k d)) = hi := by
    refine EndpointMove.ordered he (move k d) ?_
    rw [show -point k d = point k (-d) by ext; simp [point]]
    exact move k (-d)
  exact ⟨ReferenceSymmetry.invariant_of_dyadic continuous_smear_translation he.1.1.1
      (fun k d => (dyadic k d).1),
    ReferenceSymmetry.invariant_of_dyadic continuous_smear_translation he.2.1.1.1
      (fun k d => (dyadic k d).2)⟩

end QuarticField
end
