-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.ScreenTorus
public import QuarticField.GrowingApprox

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open ExteriorTests

variable {p : Parameters} {D : Domain} {n : ℕ} {B : Finset Site} {F G H : Field → ℝ}

theorem box_inside (room : Shifted.Room (core D n) B 0) (η : Pins B)
    (hf : Supported n (core D n) F) (φ : ↥B → ℝ) :
    F (boxField n B φ) = F (boxField n (core D n) ((Shifted.chart room p n η).read φ)) := by
  apply hf
  intro f h
  let e := fun i : ↥(core D n) => (Shifted.sites room i).val
  have hi : Function.Injective e := fun _ _ he => (Shifted.sites room).injective (Subtype.ext he)
  unfold boxField
  congr 1
  symm
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · intro j hj
    have hz : f (point n j.val) = 0 := by
      by_contra hh
      exact hj ⟨⟨j.val,h _ hh⟩,Subtype.ext (add_zero _)⟩
    rw [hz,zero_mul]
  · intro i
    change f (point n i.val) * φ (e i) = f (point n (i.val+0)) * φ (e i)
    rw [add_zero]

theorem box_outside (room : Shifted.Room (core D n) B 0) (η : Pins B)
    (hh : Test01 (exterior D.val) H) (φ ψ : ↥B → ℝ)
    (he : ∀ i, ¬(Shifted.chart room p n η).A i → φ i = ψ i) :
    H (boxField n B φ) = H (boxField n B ψ) := by
  apply test_congr hh
  intro f hf
  unfold boxField
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (point n i.val) = 0
  · rw [h,zero_mul,zero_mul]
  have hz : ¬(Shifted.chart room p n η).A i := by
    intro hA
    have hi : i.val - 0 ∈ core D n := hA
    rw [sub_zero] at hi
    exact hf (subset_tsupport _ h) (subset_closure (mem_core.mp hi).1)
  rw [he _ hz]

theorem box_mean (room : Shifted.Room (core D n) B 0) (η : Pins B)
    (hf : unit F) (supp : Supported n (core D n) F) (hh : Test01 (exterior D.val) H) :
    paired (pinnedField p n B η) F H = paired (pinnedField p n B η) (layer p D F n) H := by
  let c := Shifted.chart room p n η
  have pin (φ) : pins n (core D n) (boxField n B φ) = c.pin (Split.right c.A φ) := by
    funext j
    have ht := CommonTrace.one_site_box (n := n) (Shifted.layer room j).val φ
    change boxField n B φ (RecoverSpin.spinTest n (j.val+0)) / mesh n^3 =
      φ (Shifted.layer room j).val at ht
    rw [add_zero] at ht
    exact ht
  have hg : unit (layer p D F n) := mean_unit _ _ _ hf
  have eq := block c (fun _ _ => Cut.bonds_symm _ _ _) (measurable_boxField n B)
    hf hh.basic (box_inside room η supp) (box_outside room η hh) pin
  erw [paired,paired,pinnedField,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_boxField _ _).aemeasurable
      (hf.1.mul hh.basic.1).aestronglyMeasurable,
    integral_map (measurable_boxField _ _).aemeasurable
      (hg.1.mul hh.basic.1).aestronglyMeasurable]
  exact eq

theorem paired_average (p : Parameters) (ν : ProbabilityMeasure (Pins B))
    (hf : unit F) (hh : unit H) :
    paired (Mixture.state p n B ν) F H =
      ∫ η, paired (pinnedField p n B η) F H ∂ν.toMeasure :=
  GrowingApprox.average p n B ν (hf.1.mul hh.1) (M := 1) fun X => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh.norm _)).trans (hf.norm _)

theorem mixture_mean (room : Shifted.Room (core D n) B 0) {P : State}
    (hp : Mixture p n B P) (hf : unit F) (supp : Supported n (core D n) F)
    (hh : Test01 (exterior D.val) H) :
    paired P F H = paired P (layer p D F n) H := by
  obtain ⟨ν,_,hm⟩ := hp
  have he : P = Mixture.state p n B ν := by
    apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    exact (hm A hA).trans (Mixture.state_apply p n B ν A hA).symm
  have hg : unit (layer p D F n) := mean_unit _ _ _ hf
  rw [he,paired_average p ν hf hh.basic,paired_average p ν hg hh.basic]
  exact integral_congr_ae (ae_of_all _ fun η => box_mean room η hf supp hh)

/-- For all exhausting pin mixtures and enclosing tori the predictor
is the very same field function obtained from the interior site set. -/
theorem layer_mean (p : Parameters) (D : Domain) (hf : unit F)
    (supp : ∀ᶠ n in atTop, Supported n (core D n) F) :
    LayerMean p D F (layer p D F) := by
  refine ⟨Eventually.of_forall (fun n => mean_unit _ _ _ hf),?_,
    fun t ht => screen_torus p hf supp ht,?_⟩
  · intro W ho hs
    filter_upwards [nearby D ho hs] with n hn using mean_local p hf.1 hn
  intro a B L ha hL H hh
  filter_upwards [core_box ha D,ha.1.eventually supp] with j hj h
  exact mixture_mean hj (hL j) hf h hh

theorem layer_ramp (p : Parameters) (D : Domain) {d : ℕ} {f : Fin d → Test}
    (hf : ∀ i, Orthants.Positive D.val (f i)) (a : Fin d → ℝ) (k : ℕ) :
    LayerMean p D (Ramp.cylinder f a k) (layer p D (Ramp.cylinder f a k)) :=
  layer_mean p D (Test01.ramp hf a k).basic (interior_ramp hf a k)

end Prediction

end QuarticField
end
