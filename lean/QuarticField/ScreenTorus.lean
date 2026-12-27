-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceBlock

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open ExteriorTests Critical

variable {D : Domain} {n s : ℕ} {z : Site} {F H : Field → ℝ}

theorem torus_inside (p : Parameters) (fit : MovedChart.Fits n s (core D n) z)
    (hf : Supported n (core D n) F) (φ : Torus n s → ℝ) :
    F (torusField n s φ) = F (boxField n (core D n) ((MovedChart.chart fit p).read φ)) := by
  apply hf
  intro f h
  unfold torusField boxField
  congr 1
  rw [tsum_eq_sum (s := core D n) (fun x hx => by
    rw [not_ne_iff.mp (mt (h x) hx),zero_mul]), ← Finset.sum_coe_sort]
  rfl

theorem avoids {x y : Site} (h : wrap n s x = wrap n s y)
    (hx : point n x ∈ periodicExterior s D.val) (hy : point n y ∈ D.val) : False := by
  obtain ⟨k,hk⟩ := Heat.eq_image_of_wrap_eq h.symm
  rw [hk,Heat.point_images] at hy
  exact hx k (subset_closure hy)

theorem torus_outside (p : Parameters) (fit : MovedChart.Fits n s (core D n) z)
    (hh : Test01 (periodicExterior s D.val) H) (φ ψ : Torus n s → ℝ)
    (he : ∀ i, ¬(MovedChart.chart fit p).A i → φ i = ψ i) :
    H (torusField n s φ) = H (torusField n s ψ) := by
  apply test_congr hh
  intro f hf
  unfold torusField
  congr 1
  refine tsum_congr fun x => ?_
  by_cases h : f (point n x) = 0
  · rw [h,zero_mul,zero_mul]
  have hz : ¬(MovedChart.chart fit p).A (wrap n s x) := by
    intro hA
    have hcore : MovedChart.lift z (wrap n s x) ∈ core D n := hA
    exact avoids (D := D) (MovedChart.back z (wrap n s x)).symm
      (hf (subset_tsupport f h)) (mem_core.mp hcore).1
  exact congrArg (f (point n x) * ·) (he _ hz)

theorem torus_mean (p : Parameters) (fit : MovedChart.Fits n s (core D n) z)
    (hf : unit F) (supp : Supported n (core D n) F) (hh : Test01 (periodicExterior s D.val) H) :
    paired (torusState p n s) F H = paired (torusState p n s) (layer p D F n) H := by
  have hg : unit (layer p D F n) := mean_unit _ _ _ hf
  have eq := block (MovedChart.chart fit p) (Cut.bonds_symm n)
    (measurable_torusField n s) hf hh.basic (torus_inside p fit supp) (torus_outside p fit hh)
    (fun φ => funext fun j => CommonTrace.one_site j.val φ)
  have law := Laplace.periodic_eq p n s p.field
  erw [paired,paired,torusState,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField _ _).aemeasurable
      (hf.1.mul hh.basic.1).aestronglyMeasurable,
    integral_map (measurable_torusField _ _).aemeasurable
      (hg.1.mul hh.basic.1).aestronglyMeasurable]
  change (∫ φ, F (torusField n s φ) * H (torusField n s φ) ∂(periodic p n s).toMeasure) =
    ∫ φ, layer p D F n (torusField n s φ) * H (torusField n s φ) ∂(periodic p n s).toMeasure
  have hμ : (periodic p n s).toMeasure = LatticeGibbs.Quartic.gibbsMeasure (interaction n adj)
      (Laplace.constant n s p.field) (Buffered.quad p n (Torus n s))
      (Buffered.quartic p n (Torus n s)) := law
  rw [hμ]
  exact eq

theorem screen_torus (p : Parameters) (hf : unit F)
    (supp : ∀ᶠ n in atTop, Supported n (core D n) F) (hs : Encloses D.val s) :
    Screens (fun n => torusState p n s) (periodicExterior s D.val) F (layer p D F) := by
  intro H hh
  filter_upwards [core_torus hs,supp] with n hn h
  obtain ⟨z,hz⟩ := hn
  exact torus_mean p hz hf h hh

end Prediction

end QuarticField
end
