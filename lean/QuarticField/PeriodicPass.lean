-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.HeatPass

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Real
variable {n s : ℕ} {z : Site}

structure Images : Prop where
  point_images : ∀ n s z k, point n (images n s z k) = translate s (point n z) k
  tail : ∃ g : Site → ℝ, Summable g ∧ (∀ k,0 ≤ g k) ∧
    ∀ (s : ℕ) (x : Space), ‖x‖ ≤ (side s : ℝ) / 2 + 1/2 → ∀ k : Site, k ≠ 0 →
      0 < ‖translate s x k‖ ∧ (‖translate s x k‖^5)⁻¹ ≤ g k

def lattice (n s : ℕ) (z : Site) := ∑' k, green n (images n s z k)

def remainder (n s : ℕ) (z k : Site) := if k = 0 then 0 else green n (images n s z k)

theorem rest_pos (n s : ℕ) (z k : Site) : 0 ≤ remainder n s z k := by
  unfold remainder
  split
  · exact le_rfl
  · exact Free.nonnegative _ _

theorem rest_bound (h : Integrated) (im : Images) :
    ∃ g : Site → ℝ, Summable g ∧ ∀ (n s : ℕ) (z : Site), ‖point n z‖ ≤ (side s : ℝ)/2 + 1/2 →
      ∀ k, remainder n s z k ≤ g k := by
  obtain ⟨C,hC,hg⟩ := h.far_bound
  obtain ⟨g,h1,h2,h3⟩ := im.tail
  refine ⟨fun k => C*g k,h1.mul_left C,fun n s z hz k => ?_⟩
  by_cases he : k = 0
  · rw [remainder,ite_eq_left he]; exact mul_nonneg hC.le (h2 _)
  obtain ⟨hp,hb⟩ := h3 s _ hz k he
  rw [remainder,ite_eq_right he]
  apply le_trans (le_abs_self _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _),← im.point_images]
  exact hg n _

theorem spike (b : ℝ) : Summable (fun k : Site => if k = 0 then b else 0) :=
  summable_of_ne_finset_zero (s := {0}) fun k hk =>
    ite_eq_right (by simpa using hk)

theorem decompose (h : Summable (remainder n s z)) :
    lattice n s z = green n z + ∑' k, remainder n s z k := by
  have eq (k) : green n (images n s z k) =
      (if k = 0 then green n z else 0) + remainder n s z k := by
    by_cases he : k = 0 <;> simp [he,remainder,images]
  unfold lattice
  simp_rw [eq]
  rw [(spike _).tsum_add h,tsum_eq_single 0 (fun k hk => ite_eq_right hk),ite_eq_left rfl]

theorem principal (h : Integrated) (im : Images) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n s : ℕ) (z : Site), ‖point n z‖ ≤ (side s : ℝ)/2 →
      0 ≤ lattice n s z - green n z ∧ lattice n s z - green n z ≤ C := by
  obtain ⟨g,hg,hb⟩ := rest_bound h im
  refine ⟨|∑' k, g k|,abs_nonneg _,fun n s z hz => ?_⟩
  have hz' : ‖point n z‖ ≤ (side s : ℝ)/2 + 1/2 := by linarith
  have hs := Summable.of_nonneg_of_le (rest_pos n s z) (hb n s z hz') hg
  rw [decompose hs,add_sub_cancel_left]
  exact ⟨tsum_nonneg (rest_pos n s z),(hs.tsum_le_tsum (hb n s z hz') hg).trans
    (le_abs_self _)⟩

theorem lattice_bound (h : Integrated) (im : Images) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Site), ‖point n z‖ ≤ (side s : ℝ)/2 →
      |lattice n s z| * (‖point n z‖ + mesh n) ≤ C := by
  obtain ⟨A,hA,ha⟩ := h.near_bound
  obtain ⟨B,hB,hb⟩ := principal h im
  refine ⟨A+B*((side s:ℝ)/2+1),by positivity,fun n z hz => ?_⟩
  have h1 := hb n s z hz
  have h2 := ha n z
  have hp := Free.nonnegative n z
  have hm : mesh n ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  rw [abs_of_nonneg (by linarith only [hp,h1.1] : 0 ≤ lattice n s z)]
  rw [abs_of_nonneg hp] at h2
  have h3 := mul_le_mul h1.2 (add_le_add hz hm)
    (add_nonneg (norm_nonneg _) (mesh_pos n).le) hB
  linarith only [h2,h3]

theorem period_limit (h : Integrated) (im : Images) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop)
    {u : ℕ → Site} {x : Space} (hx : 0 < ‖x‖) (hsx : ‖x‖ < (side s:ℝ)/2 + 1/2)
    (hz : Tendsto (fun j => point (σ j) (u j)) atTop (𝓝 x)) :
    Tendsto (fun j => lattice (σ j) s (u j)) atTop (𝓝 (periodized s x)) := by
  obtain ⟨g,hg,hb⟩ := rest_bound h im
  obtain ⟨A,hA,ha⟩ := h.near_bound
  let f := fun j k => green (σ j) (images (σ j) s (u j) k)
  have hm : Summable (fun k : Site => (if k = 0 then A / (‖x‖/2) else 0) + g k) :=
    (spike _).add hg
  refine tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun k => potential (translate s x k)) hm ?_ ?_
  · intro k
    have hp : 0 < ‖translate s x k‖ := by
      by_cases he : k = 0
      · subst k
        have hz : (fun i => ((0 : Site) i : ℝ) : Space) = 0 := by ext; simp
        rwa [translate,hz,smul_zero,add_zero]
      obtain ⟨_,_,_,hpos⟩ := im.tail
      exact (hpos s x hsx.le k he).1
    refine h.point_limit hs hp (z := fun j => images (σ j) s (u j) k) ?_
    simp only [im.point_images,translate]
    exact hz.add_const _
  · filter_upwards [hz.norm.eventually (gt_mem_nhds hsx),
      hz.norm.eventually (lt_mem_nhds (half_lt_self hx))] with j hj hj'
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f j k from Free.nonnegative _ _)]
    have hu := hb (σ j) s (u j) hj.le k
    by_cases he : k = 0
    · rw [ite_eq_left he]
      rw [remainder,ite_eq_left he] at hu
      refine le_add_of_le_of_nonneg ?_ hu
      simp only [f,he,images,smul_zero,add_zero]
      rw [le_div_iff₀ (half_pos hx)]
      exact (mul_le_mul (le_abs_self _) (hj'.le.trans (le_add_of_nonneg_right (mesh_pos _).le))
        (half_pos hx).le (abs_nonneg _)).trans (ha _ _)
    · rw [ite_eq_right he,zero_add]
      rwa [remainder,ite_eq_right he] at hu

end Heat

end QuarticField
end
