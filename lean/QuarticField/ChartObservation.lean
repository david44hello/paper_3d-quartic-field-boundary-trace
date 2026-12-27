-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Recentering

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Recenter
open Buffered Comparison
variable {U K : Set Space} {n s : ℕ} {B D : Finset Site} {d : Site} {p : Parameters}

def read (n : ℕ) (B : Finset Site) (d : Site) (U : Set Space) (φ : ↥B → ℝ) : Inside U :=
  fun f => mesh n^3 * ∑ i, f.val (point n (i.val+d)) * φ i

theorem read_meas (n : ℕ) (B : Finset Site) (d : Site) (U : Set Space) :
    Measurable (read n B d U) := by
  unfold read; fun_prop

theorem test {F : Inside U → ℝ} (hf : Measurable F) (hb : ∀ x, F x ∈ Icc 0 1)
    (hk : ∀ x, point n x ∈ U → point n (x-d) ∈ K) :
    LocalTest n B K (F ∘ read n B d U) := by
  refine ⟨hf.comp (read_meas _ _ _ _),fun _ => hb _,fun φ ψ h => congrArg F ?_⟩
  funext f
  unfold read
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : f.val (point n (i.val+d)) = 0
  · simp [he]
  have h' := hk _ (f.property (subset_tsupport _ he))
  rw [add_sub_cancel_right] at h'
  rw [h i h']

theorem box_read (room : Shifted.Room B D d) (η : Pins D)
    (hB : ∀ x, point n x ∈ U → x-d ∈ B) (φ : ↥D → ℝ) :
    observe U (boxField n D φ) =
      read n B d U ((Shifted.chart room p n η).read φ) := by
  let e : ↥B → ↥D := fun i => (Shifted.sites room i).val
  have hi : Function.Injective e :=
    fun _ _ he => (Shifted.sites room).injective (Subtype.ext he)
  funext f
  unfold observe boxField read
  congr 1
  symm
  refine Fintype.sum_of_injective e hi _ _ ?_ (fun _ => rfl)
  intro i he
  by_cases hz : f.val (point n i.val) = 0
  · rw [hz,zero_mul]
  exact False.elim (he ⟨⟨i.val-d,hB _ (f.property (subset_tsupport _ hz))⟩,
    Subtype.ext (sub_add_cancel i.val d)⟩)

theorem torus_read (fit : TorusChart.Fits n s B)
    (hB : ∀ x, point n x ∈ U → x-d ∈ B) (φ : Torus n s → ℝ) :
    observe U (torusField n s φ) =
      read n B d U ((TorusChart.chart fit p).read (fun i => φ (Critical.wrap n s d + i))) := by
  funext f
  let g := fun x : Site => f.val (point n x) * φ (Critical.wrap n s x)
  change mesh n^3 * (∑' x, g x) = _
  rw [← (Equiv.addRight d).tsum_eq g]
  have he (x) (hx : x ∉ B) : g (x+d) = 0 := by
    have h0 : f.val (point n (x+d)) = 0 := by
      by_contra hz
      have ht := hB _ (f.property (subset_tsupport _ hz))
      rw [add_sub_cancel_right] at ht
      exact hx ht
    simp only [g,h0,zero_mul]
  simp only [Equiv.coe_addRight]
  rw [tsum_eq_sum he, ← Finset.sum_coe_sort]
  unfold read
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : Critical.wrap n s (i.val+d) = Critical.wrap n s d + Critical.wrap n s i.val := by
    ext; simp [Critical.wrap,add_comm]
  unfold g
  rw [hb]
  rfl

theorem periodic_translation (p : Parameters) (n s : ℕ) (i : Torus n s)
    (F : (Torus n s → ℝ) → ℝ) :
    (∫ φ, F (fun j => φ (i+j)) ∂(periodic p n s).toMeasure) =
      ∫ φ, F φ ∂(periodic p n s).toMeasure := by
  have hb (j k : Torus n s) : interaction n adj (i+j) (i+k) = interaction n adj j k := by
    simp only [interaction,PeriodicMass.neighbor_add]
  exact LatticeGibbs.Quartic.integral_gibbsMeasure_perm (interaction n adj)
    (fun _ => mesh n ^ 3 * p.field + 0) (fun _ => diagonal p n)
    (fun _ => p.coupling * mesh n^3) (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3))
    (Equiv.addLeft i) hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) F

theorem torus_integral (p : Parameters) (fit : TorusChart.Fits n s B)
    (hB : ∀ x, point n x ∈ U → x-d ∈ B) {F : Inside U → ℝ} (hf : Measurable F) :
    (∫ X, F (observe U X) ∂(torusState p n s).toMeasure) =
      ∫ φ, F (read n B d U φ)
        ∂((periodic p n s).map (TorusChart.chart fit p).read).toMeasure := by
  let c := TorusChart.chart fit p
  let G := (F ∘ read n B d U) ∘ c.read
  rw [torusState, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  have ea := integral_map (μ := (periodic p n s).toMeasure)
    (measurable_torusField n s).aemeasurable (hf.comp (measurable_observe U)).aestronglyMeasurable
  have eb := integral_map (μ := (periodic p n s).toMeasure)
    c.measurable.aemeasurable (hf.comp (read_meas n B d U)).aestronglyMeasurable
  refine ea.trans (Eq.trans ?_ ((periodic_translation p n s (Critical.wrap n s d) G).trans eb.symm))
  exact integral_congr_ae (ae_of_all _ fun φ => congrArg F (torus_read (p := p) fit hB φ))

end Recenter

end QuarticField
end
