-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Prediction
open scoped Pointwise

/-- All periodic copies of the closed domain form a closed set. The
integer period lattice is closed by uniform separation. -/
theorem periodic_open (D : Domain) (s : ℕ) : IsOpen (periodicExterior s D.val) := by
  let shift : Site → Space := fun k i => -((side s : ℝ) * (k i : ℝ))
  have hL : 0 < (side s : ℝ) := by unfold side; positivity
  have closed : IsClosed (range shift) := by
    apply Metric.isClosed_of_pairwise_le_dist hL
    rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ ne
    have h : k ≠ l := fun eq => ne (congrArg shift eq)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hh : 1 ≤ |(k i : ℝ) - (l i : ℝ)| := by
      rw [← Real.dist_eq,Int.dist_cast_real]
      exact Int.pairwise_one_le_dist hi
    rw [dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm (shift k - shift l) i)
    rw [Pi.sub_apply,Real.norm_eq_abs]
    unfold shift
    rw [neg_sub_neg,← mul_sub,abs_mul,abs_of_pos hL,abs_sub_comm]
    exact le_mul_of_one_le_right hL.le hh
  have eq : periodicExterior s D.val = (closure D.val + range shift)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨y,hy,_,⟨k,rfl⟩,rfl⟩
      apply hx k
      have he : (fun i => (y + shift k) i + (side s : ℝ) * (k i : ℝ)) = y := by
        ext i
        simp [shift]
      rwa [he]
    · intro hx k hk
      apply hx
      exact ⟨_,hk,shift k,⟨k,rfl⟩,by ext i; simp [shift]⟩
  rw [eq]
  exact (closed.add_left_of_isCompact D.property.2.isCompact_closure).isOpen_compl

end Prediction

end QuarticField
end
