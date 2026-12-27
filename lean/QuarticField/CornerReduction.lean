-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Inputs.Layer

@[expose] public section
noncomputable section
open scoped Classical
namespace QuarticField.Layer

variable {I : Type} {n : ℕ} {e : I → Site} {S : Finset Site}

/-- Keep precisely the nonzero pins incident to the free graph. Their
locations embed into the prescribed boundary, where the assignment is
half the pin difference, extended by zero off the image. -/
theorem Change.half_source {region : Site → Prop} {d : I → ℝ}
    (h : Change n e region d) (cover : ∀ x, region x → x ∈ S) :
    ∃ a : ↥S → ℝ, (∀ x, |a x| ≤ 1 / mesh n) ∧
      ∀ i, boundarySource n e a i = d i / 2 := by
  obtain ⟨T, inst, loc, b, hloc, hb, hreg, hd⟩ := h
  let active : T → Prop := fun j => b j ≠ 0 ∧ ∃ i, adj (e i) (loc j)
  have hmem (j : Subtype active) : loc j.val ∈ S := by
    obtain ⟨i, hi⟩ := j.property.2
    exact cover _ (hreg i j.val hi j.property.1)
  let f : Subtype active → ↥S := fun j => ⟨loc j.val, hmem j⟩
  have hf : Function.Injective f :=
    fun _ _ eq => Subtype.ext (hloc (congrArg Subtype.val eq))
  let a := Function.extend f (fun j => b j.val / 2) (fun _ => (0 : ℝ))
  have ha (j) : a (f j) = b j.val / 2 := hf.extend_apply _ _ _
  have hz (x) (hx : x ∉ Set.range f) : a x = 0 := Function.extend_apply' _ _ _ hx
  refine ⟨a, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hx
      rw [ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right (hb j.val) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (le_of_eq (by ring))
    · rw [hz x hx, abs_zero]
      exact div_nonneg zero_le_one (mesh_pos n).le
  · intro i
    rw [boundarySource, hd i, Finset.sum_div]
    calc
      _ = ∑ j : Subtype active, interaction n adj (e i) (loc j.val) * (b j.val / 2) := by
        symm
        refine Fintype.sum_of_injective f hf _ _ ?_ ?_
        · intro x hx
          rw [hz x hx, mul_zero]
        · intro j
          exact congrArg (fun t => interaction n adj (e i) (loc j.val) * t) (ha j).symm
      _ = _ := by
        refine Fintype.sum_of_injective (fun j : Subtype active => j.val)
          Subtype.val_injective _ _ ?_ ?_
        · intro j hj
          by_cases hadj : adj (e i) (loc j)
          · have hzero : b j = 0 := by
              by_contra hne
              exact hj ⟨⟨j, hne, i, hadj⟩, rfl⟩
            rw [hzero, mul_zero, zero_div]
          · simp [interaction, hadj]
        · intro j
          exact (mul_div_assoc _ _ _).symm

/-- The source parallelogram has a common midpoint. -/
theorem corner_fields {u v w z A B : I → ℝ} (h : u - w = z - v)
    (ha : ∀ i, A i = (u - w) i / 2) (hb : ∀ i, B i = (u - z) i / 2) :
    let H : I → ℝ := fun i => (u i + v i) / 2
    H + A + B = u ∧ H - A - B = v ∧ H - A + B = w ∧ H + A - B = z := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, ha i, hb i] at hi ⊢
    linarith only [hi]

/-- The original change-witness formulation follows from the comparison
for actual boundary assignments on the full core and rim. -/
theorem CornerExtremum.extremum {p : Parameters} (hc : CornerExtremum p) : Extremum p := by
  intro k n hk hkn I _ e J he hfree hJ u v w z h hu hv
  have unit (x : Site) (hx : ‖point n x‖ ≤ 8 * mesh k) : x ∈ cube n 1 := by
    rw [mem_cube (by decide : 0 < 1)]
    norm_num
    linarith only [hx, hk]
  have hsmall : mesh k ≤ 8 * mesh k := by linarith [mesh_pos k]
  obtain ⟨a, ha, hA⟩ := hu.half_source (S := core n (mesh k)) fun x hx =>
    Finset.mem_filter.mpr ⟨unit x (le_trans hx hsmall), hx⟩
  obtain ⟨b, hb, hB⟩ := hv.half_source (S := rim n (mesh k)) fun x hx =>
    Finset.mem_filter.mpr ⟨unit x (le_of_eq hx), hx⟩
  obtain ⟨eu, ev, ew, ez⟩ := corner_fields h hA hB
  have bound := hc k n hk hkn I e J he hfree hJ (fun i => (u i + v i) / 2) a b ha hb
  dsimp only at bound
  rw [eu, ev, ew, ez] at bound
  exact bound

end QuarticField.Layer
end
