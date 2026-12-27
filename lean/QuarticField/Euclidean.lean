-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace QuarticField.Surface

/-- Euclidean distance on the same coordinate functions as Space, whose
default metric is the maximum of the three coordinate distances. -/
def euclideanDist (x y : Space) : ℝ :=
  dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y)

theorem euclidean_compare (x y : Space) :
    dist x y ≤ euclideanDist x y ∧ euclideanDist x y ≤ 2 * dist x y := by
  constructor
  · exact (dist_pi_le_iff (show 0 ≤ euclideanDist x y from dist_nonneg)).mpr fun i =>
      PiLp.dist_apply_le (WithLp.toLp 2 x) (WithLp.toLp 2 y) i
  · rw [euclideanDist, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ : Fin 3, dist x y ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y i) _
      _ ≤ _ := by simp; nlinarith [sq_nonneg (dist x y)]

theorem euclidean_continuous (x : Space) : Continuous (euclideanDist x) :=
  continuous_const.dist (PiLp.lipschitzWith_toLp 2 _).continuous

theorem euclidean_triangle (x y z : Space) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z :=
  dist_triangle _ _ _

theorem euclidean_comm (x y : Space) : euclideanDist x y = euclideanDist y x :=
  dist_comm _ _

variable {S : Set Space}

theorem euclidean_attained (hS : IsCompact S) (hne : S.Nonempty) (x : Space) :
    ∃ y ∈ S, euclideanTo S x = euclideanDist x y := by
  have hn := hne.image (WithLp.toLp 2)
  have hc : IsCompact (WithLp.toLp 2 '' S) :=
    hS.image (PiLp.lipschitzWith_toLp 2 _).continuous
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hc.exists_infDist_eq_dist hn (WithLp.toLp 2 x)
  exact ⟨y,hy,he⟩

theorem euclidean_le {y : Space} (hy : y ∈ S) (x : Space) :
    euclideanTo S x ≤ euclideanDist x y :=
  Metric.infDist_le_dist_of_mem ⟨y,hy,rfl⟩

theorem surface_distance_compare (hS : IsCompact S) (hne : S.Nonempty) (x : Space) :
    Metric.infDist x S ≤ euclideanTo S x ∧ euclideanTo S x ≤ 2 * Metric.infDist x S := by
  constructor
  · refine (Metric.le_infDist (hne.image (WithLp.toLp 2))).mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy).trans (euclidean_compare x y).1
  · obtain ⟨y,hy,he⟩ := hS.exists_infDist_eq_dist hne x
    rw [he]
    refine le_trans ?_ (euclidean_compare x y).2
    exact Metric.infDist_le_dist_of_mem ⟨y,hy,rfl⟩

theorem euclideanTo_lip (S : Set Space) (x y : Space) :
    |euclideanTo S x - euclideanTo S y| ≤ euclideanDist x y := by
  have h := (Metric.lipschitz_infDist_pt (WithLp.toLp 2 '' S)).dist_le_mul
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [euclideanTo, euclideanDist, Real.dist_eq, NNReal.coe_one, one_mul] using h

end QuarticField.Surface
end
