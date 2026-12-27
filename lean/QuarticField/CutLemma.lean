-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Lattice

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Cut

/-- Infinite-lattice free-kernel bounds used for the lower bound on the
bare mass. The input is prior to the interacting estimates. -/
def GreenBounds : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, (∀ x, 0 ≤ green n x) ∧ mesh n * green n 0 ≤ M

/-- The finite ferromagnetic comparison inputs restricted to homogeneous
quartic coefficients. They consist of monotonicity in external fields,
the cubic Griffiths comparison, and the diagonal of Bauerschmidt and
Dagallier, Proposition 2.4, for arbitrary signed external fields. -/
def FiniteComparisons : Prop :=
  ∀ (V : Type) [Fintype V] (J : V → V → ℝ) (a l b : ℝ), 0 < a → 0 < l →
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → Comparisons J a l b

theorem mesh_small : Tendsto mesh atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)

theorem bare_lower (p : Parameters) (hg : GreenBounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, -C ≤ mesh n * p.bare n := by
  obtain ⟨M, hm, hb⟩ := hg
  have hl := p.positive
  refine ⟨|1+p.mass| + 12*p.coupling*M, by positivity, ?_⟩
  filter_upwards [hb, mesh_small.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  have ha := mesh_pos n
  have h0 : 0 ≤ ∑' x : Site, green n x ^ 3 := tsum_nonneg (fun x : Site => pow_nonneg (hn.1 x) 3)
  have h1 : -( |1+p.mass| ) ≤ mesh n * (1+p.mass) := by
    rw [neg_le]
    exact (neg_le_abs _).trans (by rw [abs_mul, abs_of_pos ha]; nlinarith [abs_nonneg (1+p.mass)])
  have h2 := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ 12*p.coupling by positivity)
  have h3 : 0 ≤ mesh n * (96*p.coupling^2 * mesh n^3 * ∑' x : Site, green n x ^ 3) := by positivity
  unfold Parameters.bare counterterm
  linarith only [h1, h2, h3]

variable {R : Type} [Ring R]

/-- The free and pinned subsets may have any shapes. The diagonal keeps all
six bonds and every missing neighbor not in P is assigned value zero. -/
def conditionalVolume (p : Parameters) (n : ℕ) (F P : Finset (Fin 3 → R))
    (g : ↥F → ℝ) (η : ↥P → ℝ) :=
  volumeLaw (freeBonds n F) (effective n F P g η) (mesh n) p.coupling (p.bare n)

/-- The cost bound includes the site tails, a union bound, positivity
of the conditioning event and a bound on the difference on every event. -/
def Cost {V : Type} (μ : Measure (V → ℝ)) (a c : ℝ) : Prop :=
  (∀ i, μ.real {φ | 1/a < |φ i|} ≤ 2 * Real.exp (-c / Real.sqrt a)) ∧
  ∀ S : Finset V, 0 < μ.real (admitted a S) ∧
    μ.real (admitted a S)ᶜ ≤ 2 * S.card * Real.exp (-c / Real.sqrt a) ∧
    ∀ A : Set (V → ℝ), MeasurableSet A →
      |μ.real A - μ.real (A ∩ admitted a S) / μ.real (admitted a S)| ≤
        2 * S.card * Real.exp (-c / Real.sqrt a)

/-- Lemma 2.1. A common exponent and a single fine mesh threshold work
for all free and pinned sets on both the integer lattice and periodic
quotients. The field is in physical coordinates. -/
theorem cost (p : Parameters) (hg : GreenBounds) (hc : FiniteComparisons) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ (R : Type) [Ring R] (F P : Finset (Fin 3 → R)), Disjoint F P →
      ∀ (g : ↥F → ℝ) (η : ↥P → ℝ), (∀ i, |g i| ≤ (mesh n ^ 2)⁻¹) →
      (∀ j, |η j| ≤ (mesh n)⁻¹) →
      Cost (conditionalVolume p n F P g η) (mesh n) c := by
  obtain ⟨C, hC, hb⟩ := bare_lower p hg
  have hl := p.positive
  refine ⟨rate p.coupling C, rate_pos hl C, ?_⟩
  have ht : Tendsto (fun n => 8*(1+C)*mesh n) atTop (𝓝 0) := by
    simpa using mesh_small.const_mul (8*(1+C))
  filter_upwards [hb, mesh_small.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hl)] with n hb' ha1 hsmall
  intro A _ F P hd g η hm hp
  have ha := mesh_pos n
  have sym : ∀ i j, freeBonds n F i j = freeBonds n F j i := fun i j =>
    bonds_symm n i.val j.val
  have nn : ∀ i j, 0 ≤ freeBonds n F i j := fun i j => bonds_nonneg n i.val j.val
  have row := row_cap n F
  have hcap := effective_cap hd hm hp
  have comp := hc _ _ _ _ (p.bare n) ha hl sym nn
  refine ⟨site_tail ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap, fun S =>
    ⟨admitted_pos ha hl _ _ _ S, many_sites ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap S,
      fun B _ => cut_cost ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap S B⟩⟩

theorem small_field (H : ℝ) : ∀ᶠ n in atTop, |H| ≤ (mesh n ^ 2)⁻¹ := by
  have h : Tendsto (fun n => |H| * mesh n ^ 2) atTop (𝓝 0) := by
    simpa using (mesh_small.pow 2).const_mul |H|
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← one_div, le_div_iff₀ (pow_pos (mesh_pos n) _)]
  exact hn.le

theorem pinned_cost (p : Parameters) (hg : GreenBounds) (hc : FiniteComparisons) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (B : Finset Site) (η : Pins B),
      admissible n (B := B) η → Cost (pinned p n B η).toMeasure (mesh n) c := by
  obtain ⟨c, hpos, hs⟩ := cost p hg hc
  refine ⟨c, hpos, ?_⟩
  filter_upwards [hs, small_field p.field] with n hn hf
  intro B η hη
  have hd : Disjoint B (exteriorSites B) := by
    exact Finset.disjoint_left.mpr fun i hi he => (Finset.mem_sdiff.mp he).2 hi
  exact hn ℤ B (exteriorSites B) hd (fun _ => p.field) η (fun _ => hf) hη

theorem periodic_cost (p : Parameters) (hg : GreenBounds) (hc : FiniteComparisons) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ s, Cost (periodic p n s).toMeasure (mesh n) c := by
  obtain ⟨C, hC, hb⟩ := bare_lower p hg
  have hl := p.positive
  refine ⟨rate p.coupling C, rate_pos hl C, ?_⟩
  have ht : Tendsto (fun n => 8*(1+C)*mesh n) atTop (𝓝 0) := by
    simpa using mesh_small.const_mul (8*(1+C))
  filter_upwards [hb, mesh_small.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hl), small_field p.field] with n hb' ha1 hsmall hf
  intro s
  let J : Torus n s → Torus n s → ℝ := interaction n adj
  let h : Torus n s → ℝ := fun _ => mesh n ^ 3 * p.field + 0
  have ha := mesh_pos n
  have sym : ∀ i j, J i j = J j i := bonds_symm n
  have nn : ∀ i j, 0 ≤ J i j := bonds_nonneg n
  have row : ∀ i, ∑ j, J i j ≤ 6 * mesh n := fun i => bonds_le n i Finset.univ
  have hcap : FieldCap J h (mesh n) := by
    intro i
    have hr := (div_le_iff₀ ha).mpr (row i)
    unfold h
    rw [add_zero, abs_mul, abs_of_pos (pow_pos ha _)]
    exact (mul_le_mul_of_nonneg_left hf (pow_pos ha _).le).trans
      (le_trans (le_of_eq (show mesh n ^ 3 * (mesh n ^ 2)⁻¹ = mesh n by field_simp))
        (le_add_of_nonneg_right (sub_nonneg.mpr hr)))
  have comp := hc _ _ _ _ (p.bare n) ha hl sym nn
  change Cost (volumeLaw J h (mesh n) p.coupling (p.bare n)) (mesh n) _
  exact ⟨site_tail ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap, fun S =>
    ⟨admitted_pos ha hl _ _ _ S, many_sites ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap S,
      fun B _ => cut_cost ha ha1.le hl hC hb' hsmall.le sym nn row comp hcap S B⟩⟩

/-- A genuine cut law exists, since the conditioning cube has positive probability. -/
theorem positive_pins (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    0 < (pinned p n B η).toMeasure.real (admitted (mesh n) Finset.univ) := by
  exact admitted_pos (mesh_pos n) p.positive (p.bare n) (freeBonds n B)
    (effective n B (exteriorSites B) (fun _ => p.field) η) Finset.univ

end Cut

end QuarticField
end
