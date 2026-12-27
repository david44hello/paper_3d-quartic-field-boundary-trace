-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.OrderLimit
public import QuarticField.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff

namespace QuarticField.Patch

theorem jet_add (f g : Test) : jet (f + g) = jet f + jet g := by
  funext j
  have hf : ⇑(jet f j) =ᵐ[volume] iteratedFDeriv ℝ j.val f := MemLp.coeFn_toLp _
  have hg : ⇑(jet g j) =ᵐ[volume] iteratedFDeriv ℝ j.val g := MemLp.coeFn_toLp _
  have hfg : ⇑(jet (f + g) j) =ᵐ[volume] iteratedFDeriv ℝ j.val (f + g) :=
    MemLp.coeFn_toLp _
  rw [Pi.add_apply]
  apply Lp.ext
  refine hfg.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [hf,hg] with x hx hy
  rw [Pi.add_apply,hx,hy]
  exact iteratedFDeriv_add_apply (f.contDiff.of_le (by simp)).contDiffAt
    (g.contDiff.of_le (by simp)).contDiffAt

theorem jet_linear : IsLinearMap ℝ jet := ⟨jet_add,jet_smul⟩

def jetLinear : Test →ₗ[ℝ] Jet where
  toFun := jet
  map_add' := jet_add
  map_smul' := jet_smul

@[simp] theorem jetLinear_apply (f : Test) : jetLinear f = jet f := rfl

@[simp] theorem jet_zero : jet 0 = 0 := jetLinear.map_zero

/-- Tests with support in the closed ball of integer radius d. -/
def tests (d : ℕ) : Submodule ℝ Test where
  carrier := regionTests (Metric.closedBall 0 (d:ℝ))
  zero_mem' := by simp [regionTests]
  add_mem' := fun {f g} hf hg => (tsupport_add f g).trans (union_subset hf hg)
  smul_mem' := fun c f hf => (tsupport_smul_subset_right (fun _ => c) f).trans hf

theorem mem_tests {d : ℕ} {f : Test} :
    f ∈ tests d ↔ f ∈ regionTests (Metric.closedBall 0 (d:ℝ)) := Iff.rfl

/-- The image has the norm induced from the finite product of L² spaces. -/
def space (d : ℕ) : Submodule ℝ Jet := (tests d).map jetLinear

abbrev Dual (d : ℕ) := ↥(space d) →L[ℝ] ℝ

def entry (d : ℕ) (f : ↥(tests d)) : ↥(space d) :=
  ⟨jet f.val,Submodule.mem_map.mpr ⟨f.val,f.property,rfl⟩⟩

theorem entry_surjective (d : ℕ) : Function.Surjective (entry d) := by
  intro x
  obtain ⟨f,hf,he⟩ := Submodule.mem_map.mp x.property
  exact ⟨⟨f,hf⟩,Subtype.ext he⟩

@[simp] theorem entry_val (d : ℕ) (f : ↥(tests d)) : (entry d f).val = jet f.val := rfl

theorem norm_entry (d : ℕ) (f : ↥(tests d)) : ‖entry d f‖ = sobolev3 f.val := rfl

def entryLinear (d : ℕ) : ↥(tests d) →ₗ[ℝ] ↥(space d) where
  toFun := entry d
  map_add' f g := Subtype.ext (jet_add f.val g.val)
  map_smul' c f := Subtype.ext (jet_smul c f.val)

@[simp] theorem entryLinear_apply (d : ℕ) (f : ↥(tests d)) :
    entryLinear d f = entry d f := rfl

/-- The local Sobolev bound kills the kernel of the jet map. Descend
the linear functional to the image and retain the same norm bound. -/
theorem exists_read (d : ℕ) (X : SobolevField) :
    ∃ L : Dual d, ∀ f : ↥(tests d), L (entry d f) = X.val f.val := by
  let F : ↥(tests d) →ₗ[ℝ] ℝ :=
    { toFun := fun f => X.val f.val
      map_add' := fun f g => X.property.1 f.val g.val
      map_smul' := fun c f => X.property.2.1 c f.val }
  obtain ⟨C,_,hC⟩ := X.property.2.2 _ (isCompact_closedBall (0 : Space) (d:ℝ))
  have bound (f : ↥(tests d)) : ‖F f‖ ≤ C * ‖entry d f‖ := by
    have hz : X.val 0 = 0 := by simpa using X.property.2.1 0 0
    have h := hC f.val f.property 0 (tests d).zero_mem
    rw [hz,sub_zero,jet_zero,dist_zero_right] at h
    rw [Real.norm_eq_abs]
    exact h
  have hk : LinearMap.ker (entryLinear d) ≤ LinearMap.ker F := by
    intro f hf
    have he : entry d f = 0 := LinearMap.mem_ker.mp hf
    have h := bound f
    rw [he,norm_zero,mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let e := LinearMap.liftOfSurjective (f := entryLinear d) (M₃ := ℝ) (entry_surjective d)
  let L := e ⟨F,hk⟩
  have he : L.comp (entryLinear d) = F := congrArg Subtype.val (e.symm_apply_apply ⟨F,hk⟩)
  have hl (f : ↥(tests d)) : L (entry d f) = F f := DFunLike.congr_fun he f
  have hb (x : ↥(space d)) : ‖L x‖ ≤ C * ‖x‖ := by
    obtain ⟨f,rfl⟩ := entry_surjective d x
    rw [hl]
    exact bound f
  exact ⟨L.mkContinuous C hb,hl⟩

def read (d : ℕ) (X : SobolevField) : Dual d := (exists_read d X).choose

@[simp] theorem read_entry (d : ℕ) (X : SobolevField) (f : ↥(tests d)) :
    read d X (entry d f) = X.val f.val := (exists_read d X).choose_spec f

/-- The operator norm on the dual is controlled exactly by the test
unit ball. Surjectivity is enough even for a nonclosed jet image. -/
theorem dual_norm_le_iff (d : ℕ) (L : Dual d) {C : ℝ} (hc : 0 ≤ C) :
    ‖L‖ ≤ C ↔ ∀ f : ↥(tests d), sobolev3 f.val ≤ 1 → |L (entry d f)| ≤ C := by
  constructor
  · intro h f hf
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg L) ((norm_entry d f).trans_le hf)).trans h)
  · intro h
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => ?_
    obtain ⟨f,rfl⟩ := entry_surjective d x
    rw [Real.norm_eq_abs]
    exact h f ((norm_entry d f).symm.trans_le hx.le)

theorem dual_dist {d : ℕ} (L M : Dual d) : dist L M = ‖L - M‖ :=
  dist_eq_norm L M

theorem tendsto_dual_iff {d : ℕ} (L : ℕ → Dual d) (M : Dual d) :
    Tendsto L atTop (𝓝 M) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, dist (L n) M < ε :=
  Metric.tendsto_nhds (u := L) (a := M)

theorem dist_read_le_iff (d : ℕ) (X Y : SobolevField) {C : ℝ} (hc : 0 ≤ C) :
    dist (read d X) (read d Y) ≤ C ↔
      ∀ f ∈ regionTests (Metric.closedBall 0 (d:ℝ)), sobolev3 f ≤ 1 →
        |X.val f - Y.val f| ≤ C := by
  rw [dual_dist,dual_norm_le_iff d _ hc]
  change (∀ f : ↥(tests d), sobolev3 f.val ≤ 1 →
    |read d X (entry d f) - read d Y (entry d f)| ≤ C) ↔ _
  simp only [read_entry]
  exact ⟨fun h f hf => h ⟨f,hf⟩,fun h f => h f.val f.property⟩

/-- The closed integer balls are cofinal among compact sets. Uniform
convergence on their test unit balls gives precisely local convergence. -/
theorem convergence (X : ℕ → SobolevField) (Y : SobolevField) :
    LocalConvergence (fun n => (X n).val) Y.val ↔
      ∀ d, Tendsto (fun n => read d (X n)) atTop (𝓝 (read d Y)) := by
  constructor
  · intro h d
    refine (tendsto_dual_iff _ _).mpr fun ε he => ?_
    filter_upwards [h _ (isCompact_closedBall (0 : Space) (d:ℝ)) _ (half_pos he)] with n hn
    exact lt_of_le_of_lt ((dist_read_le_iff d (X n) Y (half_pos he).le).mpr
      (fun f hf hs => (hn f hf hs).le)) (half_lt_self he)
  · intro h K hk ε he
    obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall 0
    obtain ⟨d,hd⟩ := exists_nat_gt r
    have hK := hr.trans (Metric.closedBall_subset_closedBall hd.le)
    filter_upwards [(tendsto_dual_iff _ _).mp (h d) ε he] with n hn
    intro f hf hs
    have hb := (dist_read_le_iff d (X n) Y dist_nonneg).mp le_rfl
    exact (hb f (Subset.trans hf hK) hs).trans_lt hn

end QuarticField.Patch
end
