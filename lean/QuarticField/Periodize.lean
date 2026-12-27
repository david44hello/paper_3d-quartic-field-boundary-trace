-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatLine
public import QuarticField.PeriodicInverse

@[expose] public section
noncomputable section
open scoped Classical
namespace QuarticField.Heat
open Critical

variable {n s : ℕ} {x y : Site}

theorem images_injective (n s : ℕ) (x : Site) : Function.Injective (images n s x) := by
  intro k l h
  have he := add_left_cancel (show x + period n s • k = x + period n s • l from h)
  funext i
  have hi := congrFun he i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne (period n s))) hi

theorem green_images_summable (n s : ℕ) (x : Site) :
    Summable (fun k => green n (images n s x k)) :=
  (Free.green_summable n).comp_injective (images_injective n s x)

theorem wrap_images (n s : ℕ) (x k : Site) :
    wrap n s (images n s x k) = wrap n s x := by
  funext i
  simp [wrap, images, nsmul_eq_mul]

theorem eq_image_of_wrap_eq (h : wrap n s x = wrap n s y) :
    ∃ k : Site, x = images n s y k := by
  have hd (i : Fin 3) : (period n s : ℤ) ∣ x i - y i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun h i
  choose k hk using hd
  refine ⟨k,?_⟩
  funext i
  rw [images, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hk i]
  abel

def imageSum (n s : ℕ) (x : Site) := ∑' k, green n (images n s x k)

theorem imageSum_congr (h : wrap n s x = wrap n s y) :
    imageSum n s x = imageSum n s y := by
  obtain ⟨a,rfl⟩ := eq_image_of_wrap_eq h
  unfold imageSum
  rw [← (Equiv.addLeft a).tsum_eq (fun k => green n (images n s y k))]
  simp only [Equiv.coe_addLeft, images, smul_add, add_assoc]

/-- The source has exactly one lift in the zero residue class and none elsewhere. -/
private theorem image_source (n s : ℕ) (x : Site) :
    (∑' k, if images n s x k = 0 then (mesh n)⁻¹ else 0) =
      if wrap n s x = 0 then (mesh n)⁻¹ else 0 := by
  have hz : wrap n s 0 = 0 := by ext; simp [wrap]
  by_cases hx : wrap n s x = 0
  · obtain ⟨a,ha⟩ := eq_image_of_wrap_eq (hz.trans hx.symm)
    rw [ite_eq_left hx, tsum_eq_single a, ite_eq_left ha.symm]
    intro k hk
    exact ite_eq_right fun h => hk (images_injective n s x (h.trans ha))
  · have he (k) : images n s x k ≠ 0 := fun h =>
      hx ((wrap_images n s x k).symm.trans ((congrArg (wrap n s) h).trans hz))
    simp [hx,he]

private theorem shift_image (n s : ℕ) (x k : Site) (i : Fin 3) (a : ℤ) :
    shift (images n s x k) i a = images n s (shift x i a) k := by
  unfold shift images
  exact add_right_comm _ _ _

/-- Sum the infinite-lattice resolvent equation over all lifts of a site.
The mesh normalization is still that of the free lattice equation. -/
theorem image_equation (n s : ℕ) (x : Site) :
    (mesh n ^ 2 + 6) * imageSum n s x =
      (if wrap n s x = 0 then (mesh n)⁻¹ else 0) +
        ∑ i, (imageSum n s (shift x i 1) + imageSum n s (shift x i (-1))) := by
  let T := fun z : Site => if z = 0 then (mesh n)⁻¹ else 0
  have ht : Summable T := summable_of_ne_finset_zero (s := {0}) fun z hz => by
    simp at hz; simp [T,hz]
  have hT : Summable (fun k => if images n s x k = 0 then (mesh n)⁻¹ else 0) :=
    ht.comp_injective (images_injective n s x)
  let N := fun (i : Fin 3) (k : Site) => green n (images n s (shift x i 1) k) +
    green n (images n s (shift x i (-1)) k)
  have hs (i : Fin 3) (_ : i ∈ Finset.univ) : Summable (N i) :=
    (green_images_summable n s _).add (green_images_summable n s _)
  have he (i : Fin 3) : (∑' k, N i k) =
      imageSum n s (shift x i 1) + imageSum n s (shift x i (-1)) :=
    (green_images_summable n s _).tsum_add (green_images_summable n s _)
  simp_rw [← he]
  rw [imageSum, ← (green_images_summable n s x).tsum_mul_left,
    ← image_source, ← Summable.tsum_finsetSum hs, ← hT.tsum_add (summable_sum hs)]
  refine tsum_congr fun k => ?_
  simpa only [N,shift_image] using Free.equation n (images n s x k)

private theorem wrap_sub (n s : ℕ) (x y : Site) :
    wrap n s (x - y) = wrap n s x - wrap n s y := by
  ext; simp [wrap]

private theorem step_wrap (n s : ℕ) (x : Site) (i : Fin 3) (b : Bool) :
    Geometry.step (wrap n s x) (i,b) = wrap n s (shift x i (if b then 1 else -1)) := by
  funext j
  cases b <;> by_cases h : j = i <;> simp [Geometry.step,wrap,shift,h]

private theorem shift_sub (x y : Site) (i : Fin 3) (a : ℤ) :
    shift x i a - y = shift (x-y) i a := by
  unfold shift
  abel

private def column (n s : ℕ) (y : Site) (q : Torus n s) :=
  imageSum n s (coord q - y)

private theorem column_wrap (n s : ℕ) (y x : Site) :
    column n s y (wrap n s x) = imageSum n s (x-y) := by
  apply imageSum_congr
  rw [wrap_sub,wrap_coord,wrap_sub]

/-- In the counting convention the operator supplies one further factor
of the mesh, turning the free source into a unit charge. -/
private theorem column_equation (n s : ℕ) (y : Site) :
    Infrared.operator (interaction n adj) (mesh n ^ 3) (column n s y) =
      Infrared.charge (wrap n s y) := by
  funext q
  obtain ⟨x,rfl⟩ : ∃ x, wrap n s x = q := ⟨coord q,wrap_coord q⟩
  have hδ : mesh n * (if wrap n s (x-y) = 0 then (mesh n)⁻¹ else 0) =
      Infrared.charge (wrap n s y) (wrap n s x) := by
    simp only [wrap_sub, Infrared.charge, sub_eq_zero]
    split_ifs <;> simp [(mesh_pos n).ne']
  change Infrared.L (interaction n adj) (column n s y) (wrap n s x) +
    mesh n ^ 3 * column n s y (wrap n s x) = _
  rw [← hδ, Infrared.L]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Geometry.degree,
    Geometry.bond_sum, step_wrap, column_wrap, shift_sub, ↓reduceIte, Bool.false_eq_true]
  linear_combination mesh n * (image_equation n s (x-y))

/-- The actual periodic massive covariance is the sum of the free lattice
Green function over all period translates of the original displacement. -/
theorem periodize (n s : ℕ) (x y : Site) :
    Infrared.freePair n s (wrap n s x) (wrap n s y) =
      ∑' k : Site, green n (images n s (x-y) k) := by
  have h : Infrared.inverse n s (Infrared.charge (wrap n s y)) = column n s y := by
    apply (Infrared.bijective (Cut.bonds_symm n) (Cut.bonds_nonneg n)
      (pow_pos (mesh_pos n) 3)).injective
    rw [Infrared.equation, column_equation]
  rw [Infrared.freePair, h, column_wrap]
  rfl

end QuarticField.Heat
end
