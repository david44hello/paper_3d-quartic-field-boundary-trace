-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.BlockPrediction
public import QuarticField.GridSurface
public import QuarticField.LocalSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open GridSurface RecoverSpin ExteriorTests
variable {D : Domain} {n s : ℕ} {x : Site} {W : Set Space}

def core (D : Domain) (n : ℕ) : Finset Site :=
  (Recenter.sites n D.property.2).choose.filter (fun x => x ∉ siteActive n (frontier D.val))

theorem mem_core : x ∈ core D n ↔ point n x ∈ D.val ∧ x ∉ siteActive n (frontier D.val) := by
  rw [core,Finset.mem_filter,(Recenter.sites n D.property.2).choose_spec x]

/-- All pins that influence a free site of the core are on the chosen
separating layer. In particular they are still inside the open domain. -/
theorem pin_layer (hx : x ∈ exteriorSites (core D n)) :
    point n x ∈ D.val ∧ x ∈ siteActive n (frontier D.val) := by
  obtain ⟨y,hy,h⟩ := TorusChart.exterior_neighbor hx
  obtain ⟨hi,hoff⟩ := mem_core.mp hy
  have hd : point n x ∈ D.val := by
    by_contra he
    exact hoff (site_separation h hi he).1
  exact ⟨hd,by_contradiction fun he => (Finset.mem_sdiff.mp hx).2 (mem_core.mpr ⟨hd,he⟩)⟩

theorem frontier_compact (D : Domain) : IsCompact (frontier D.val) :=
  D.property.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem nearby (D : Domain) (ho : IsOpen W) (hs : frontier D.val ⊆ W) :
    ∀ᶠ n in atTop, ∀ x ∈ exteriorSites (core D n), spinTest n x ∈ regionTests W := by
  obtain ⟨V,hv,hv',hw,hk⟩ := exists_open_between_and_isCompact_closure
    (frontier_compact D) ho hs
  filter_upwards [eventually_near_subset (frontier_compact D) hv hv',
    CommonTrace.inside hk ho hw] with n h₁ h₂
  intro x hx
  obtain ⟨y,hy,hd⟩ := (pin_layer hx).2
  exact h₂ x (subset_closure (h₁ y hy _ hd))

theorem inside_test {f : Test} (hf : f ∈ regionTests D.val) :
    ∀ᶠ n in atTop, ∀ x : Site, f (point n x) ≠ 0 → x ∈ core D n := by
  have away : frontier D.val ⊆ (tsupport f)ᶜ := by
    intro x hx h
    exact hx.2 (D.property.1.1.interior_eq.symm ▸ hf h)
  filter_upwards [eventually_near_subset (frontier_compact D) (isClosed_tsupport f).isOpen_compl
    away] with n hn
  intro x hx
  have hu := subset_tsupport f hx
  refine mem_core.mpr ⟨hf hu,?_⟩
  rintro ⟨y,hy,hd⟩
  exact hn y hy _ hd hu

def Supported (n : ℕ) (B : Finset Site) (F : Field → ℝ) :=
  ∀ X Y : Field, (∀ f : Test, (∀ x : Site, f (point n x) ≠ 0 → x ∈ B) →
    X f = Y f) → F X = F Y

theorem interior_ramp {d : ℕ} {f : Fin d → Test} (hf : ∀ i, Orthants.Positive D.val (f i))
    (a : Fin d → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, Supported n (core D n) (Ramp.cylinder f a k) := by
  filter_upwards [eventually_all.mpr (fun i => inside_test (D := D) (hf i).1)] with n hn
  intro X Y h
  exact congrArg (Ramp.product a k Finset.univ) (funext fun i => h _ (hn i))

theorem core_box {a : ℕ → ℕ} {B : ℕ → Finset Site} (ha : Exhausts a B) (D : Domain) :
    ∀ᶠ j in atTop, Shifted.Room (core D (a j)) (B j) 0 := by
  obtain ⟨R,hR⟩ := D.property.2.subset_closedBall (0 : Space)
  filter_upwards [ha.2.2 R] with j hj
  have h (x) (hx : point (a j) x ∈ D.val) : x + 0 ∈ B j := by
    rw [add_zero]
    apply hj
    simpa only [Metric.mem_closedBall,dist_zero_right] using hR hx
  exact ⟨fun x hx => h x (mem_core.mp hx).1,fun x hx => h x (pin_layer hx).1⟩

theorem core_torus (hs : Encloses D.val s) :
    ∀ᶠ n in atTop, ∃ z, MovedChart.Fits n s (core D n) z := by
  filter_upwards [MovedChart.charts hs] with n hn
  exact hn _ fun _ h => (mem_core.mp h).1

def layer (p : Parameters) (D : Domain) (F : Field → ℝ) (n : ℕ) :=
  mean p n (core D n) F

end Prediction

end QuarticField
end
