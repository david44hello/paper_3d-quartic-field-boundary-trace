-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PairConsequences
public import QuarticField.OrderLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace PeriodTest
open scoped ContDiff
open Real PeriodicMass

def window (s : ℕ) (t : ℝ) :=
  smoothTransition (t + (side s:ℝ)) - smoothTransition t

theorem length_one (s : ℕ) : 1 ≤ (side s:ℝ) := by
  exact_mod_cast (show 1 ≤ side s by unfold side; omega)

theorem within {s : ℕ} {t : ℝ} (h : window s t ≠ 0) : -(side s:ℝ) < t ∧ t < 1 := by
  have hs := length_one s
  constructor
  · by_contra! ht
    exact h (by rw [window, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero])
  · by_contra! ht
    exact h (by rw [window, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le ht, sub_self])

theorem unity (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ side s) :
    window s t + window s (t - side s) = 1 := by
  have hs := length_one s
  unfold window
  rw [smoothTransition.one_of_one_le (by linarith), sub_add_cancel,
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr hb)]
  ring

def product (s : ℕ) (x : Space) := ∏ i, window s (x i)

theorem product_smooth (s : ℕ) : ContDiff ℝ ∞ (product s) := by
  have hd (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => window s (x i)) :=
    (smoothTransition.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).add
      contDiff_const)).sub (smoothTransition.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i))
  unfold product
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  exact (hd 0).mul ((hd 1).mul (hd 2))

theorem support {s : ℕ} {x : Space} (h : product s x ≠ 0) (i : Fin 3) :
    -(side s:ℝ) < x i ∧ x i < 1 :=
  within (fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he))

theorem compact (s : ℕ) : HasCompactSupport (product s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc
    (a := fun _ : Fin 3 => -(side s : ℝ)) (b := fun _ => (1:ℝ)))
  intro x hx
  exact ⟨fun i => (support hx i).1.le, fun i => (support hx i).2.le⟩

def test (s : ℕ) : Test :=
  ⟨product s, product_smooth s, compact s, by simp⟩

variable {n s : ℕ}

def offset (u : ZMod (period n s)) (b : Bool) : ℤ :=
  if b then u.val else (u.val:ℤ) - period n s

theorem offset_mod (u : ZMod (period n s)) (b : Bool) :
    (offset u b : ZMod (period n s)) = u := by cases b <;> simp [offset]

theorem offset_inj (u : ZMod (period n s)) : Function.Injective (offset u) := by
  intro b c h
  have := Geometry.long n s
  cases b <;> cases c <;> simp [offset] at * <;> omega

theorem offset_surj {z : ℤ} (ha : -(period n s:ℤ) ≤ z) (hb : z < (period n s:ℤ)) :
    ∃ b, offset (n := n) (s := s) (z : ZMod _) b = z := by
  by_cases hz : 0 ≤ z
  · refine ⟨true, ?_⟩
    have e := ZMod.val_intCast (n := period n s) z
    rw [Int.emod_eq_of_lt hz hb] at e
    exact e
  · refine ⟨false, ?_⟩
    have h := ZMod.val_intCast (n := period n s) (z + period n s)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at h
    simp only [offset, Bool.false_eq_true, ↓reduceIte, h, add_sub_cancel_right]

def lifts (v : Torus n s × (Fin 3 → Bool)) : Site := fun i => offset (v.1 i) (v.2 i)

theorem lifts_inj : Function.Injective (lifts (n := n) (s := s)) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ he
  have e : u = v := by
    ext i
    have h := congrArg (fun x : ℤ => (x : ZMod (period n s))) (congrFun he i)
    simpa only [lifts, offset_mod] using h
  subst v
  exact Prod.ext rfl (funext fun i => offset_inj (u i) (congrFun he i))

theorem covers (z : Site) (hz : test s (point n z) ≠ 0) :
    z ∈ Finset.univ.image (lifts (n := n) (s := s)) := by
  have ha := mesh_pos n
  have hs := length_one s
  have h (i : Fin 3) := support (s := s) (x := point n z) hz i
  have e (i : Fin 3) : ∃ b, offset (n := n) (s := s) (z i : ZMod _) b = z i := by
    obtain ⟨hlo,hhi⟩ := h i
    unfold point at hlo hhi
    have h1 : -(period n s : ℝ) ≤ z i := by
      apply le_of_mul_le_mul_left _ ha
      rw [mul_neg, Geometry.mesh_period]
      exact hlo.le
    have h2 : (z i:ℝ) < period n s := by
      apply lt_of_mul_lt_mul_left _ ha.le
      rw [Geometry.mesh_period]
      exact hhi.trans_le hs
    exact offset_surj (by exact_mod_cast h1) (by exact_mod_cast h2)
  choose b hb using e
  exact Finset.mem_image.mpr ⟨((fun i : Fin 3 => (z i : ZMod (period n s))),b),Finset.mem_univ _,funext hb⟩

theorem offset_weight (u : ZMod (period n s)) :
    (∑ b : Bool, window s (mesh n * offset u b)) = 1 := by
  have ha := mesh_pos n
  have hb : mesh n * (u.val:ℝ) ≤ side s := by
    rw [← Geometry.mesh_period n s]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (ZMod.val_lt u).le) ha.le
  rw [Fintype.sum_bool]
  simp only [offset, ↓reduceIte, Bool.false_eq_true, Int.cast_natCast, Int.cast_sub, mul_sub,
    Geometry.mesh_period]
  exact unity s (by positivity) hb

theorem partition (x : Torus n s) :
    (∑ b : Fin 3 → Bool, test s (point n (lifts (x,b)))) = 1 := by
  have he := Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => window s (mesh n * offset (x i) b))
  simp_rw [offset_weight, Finset.prod_const_one] at he
  exact he.symm

theorem integral (φ : Torus n s → ℝ) :
    torusField n s φ (test s) = mesh n^3 * ∑ x, φ x := by
  unfold torusField
  congr 1
  rw [tsum_eq_sum (s := Finset.univ.image (lifts (n := n) (s := s))) (by
    intro z hz
    rw [not_not.mp (mt (covers z) hz), zero_mul]), Finset.sum_image lifts_inj.injOn,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (b : Fin 3 → Bool) : (fun i => (lifts (x,b) i : ZMod (period n s))) = x :=
    funext fun i => offset_mod _ _
  simp_rw [he, ← Finset.sum_mul, partition, one_mul]

/-- A smooth compactly supported representative of the spatial mean,
with an exact equality on every periodic lattice of this side. -/
def normalized (s : ℕ) : Test := ((side s : ℝ)^3)⁻¹ • test s

theorem recover (φ : Torus n s → ℝ) :
    torusField n s φ (normalized s) = PeriodicMass.average s n φ := by
  rw [normalized, (Evaluation.torus_atomic n s φ).local.2.1, integral]
  unfold PeriodicMass.average
  ring

end PeriodTest

end QuarticField
end
