-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.FixedDistance

@[expose] public section
noncomputable section
open Filter
open scoped Classical
namespace QuarticField.Comparison

/-- Translate one finite net to every covering cube. Keep a lattice site
in each occupied cell, so the new centres still lie in the original cubes. -/
theorem lattice_piece_net (w : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℕ, ∀ (n : ℕ) (C : Finset Space), ∃ (m : ℕ) (z : Fin m → Site),
      m ≤ d * C.card ∧
      (∀ u : Site, (∃ c ∈ C, dist (point n u) c ≤ w/2) →
        ∃ j, dist (point n u) (point n (z j)) ≤ r) ∧
      ∀ j, ∃ c ∈ C, dist (point n (z j)) c ≤ w/2 := by
  obtain ⟨T, _, ht, hcover⟩ :=
    (isCompact_closedBall (0 : Space) (w/2)).finite_cover_balls (half_pos hr)
  let N := ht.toFinset
  refine ⟨N.card, fun n C => ?_⟩
  let cell (p : Space × Space) (u : Site) :=
    dist (point n u) p.2 ≤ w/2 ∧ dist (point n u) (p.2 + p.1) ≤ r/2
  let D := (N.product C).filter (fun p => ∃ u, cell p u)
  have occupied (p : ↥D) : ∃ u, cell p.val u :=
    (Finset.mem_filter.mp p.property).2
  choose rep hrep using occupied
  let e := Fintype.equivFin ↥D
  refine ⟨Fintype.card ↥D, fun j => rep (e.symm j), ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product _ _)
  · rintro u ⟨c, hc, hu⟩
    have hmem : point n u - c ∈ Metric.closedBall (0 : Space) (w/2) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hu
    obtain ⟨t, h⟩ := Set.mem_iUnion.mp (hcover hmem)
    obtain ⟨ht', hb⟩ := Set.mem_iUnion.mp h
    have hcell : cell (t,c) u := by
      refine ⟨hu, ?_⟩
      change dist (point n u) (c + t) ≤ r/2
      rw [dist_eq_norm, sub_add_eq_sub_sub, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hb).le
    let p : ↥D := ⟨(t,c), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ht.mem_toFinset.mpr ht', hc⟩, u, hcell⟩⟩
    refine ⟨e p, ?_⟩
    simp only [e.symm_apply_apply]
    exact (dist_triangle_right _ _ (c + t)).trans
      ((add_le_add hcell.2 (hrep p).2).trans_eq (add_halves r))
  · intro j
    let p := e.symm j
    exact ⟨p.val.2, (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).2,
      (hrep p).1⟩

/-- The geometric split for fixed-distance comparison. Choose a lift and
one piece for each marked torus site, even when the original cubes overlap. -/
theorem piece_cover {w r : ℝ} (hw : 0 < w) (_hw' : w ≤ 1/4)
    (hr : 0 < r) (hrw : r ≤ w/20) :
    ∃ d : ℕ, ∀ᶠ n in atTop, ∀ s (A : Torus n s → Prop) (C : Finset Space),
      (∀ c ∈ C, ∀ u : Site, dist (point n u) c ≤ 3*w/2 → A (Critical.wrap n s u)) →
      ∃ (L : Split.In A → Prop) (m : ℕ) (part : Split.Out L → Fin m) (z : Fin m → Site),
        m ≤ d * C.card ∧
        (∀ i : Split.Out L, ∃ u : Site, Critical.wrap n s u = i.val.val ∧
          dist (point n u) (point n (z (part i))) ≤ r) ∧
        (∀ j u, dist (point n u) (point n (z j)) ≤ 8*r → A (Critical.wrap n s u)) ∧
        (∀ u : Site, (∃ c ∈ C, dist (point n u) c ≤ w/2) →
          ∃ i : Split.Out L, i.val.val = Critical.wrap n s u) := by
  obtain ⟨d, hd⟩ := lattice_piece_net w hr
  refine ⟨d, Eventually.of_forall fun n s A C hA => ?_⟩
  obtain ⟨m, z, hm, hnet, hz⟩ := hd n C
  let marked (x : Torus n s) := ∃ u : Site, Critical.wrap n s u = x ∧
    ∃ c ∈ C, dist (point n u) c ≤ w/2
  let L : Split.In A → Prop := fun i => ¬ marked i.val
  have assign (i : Split.Out L) : ∃ j : Fin m, ∃ u : Site,
      Critical.wrap n s u = i.val.val ∧ dist (point n u) (point n (z j)) ≤ r := by
    have hi : marked i.val.val := not_not.mp i.property
    obtain ⟨u, eq, hu⟩ := hi
    obtain ⟨j, hj⟩ := hnet u hu
    exact ⟨j, u, eq, hj⟩
  refine ⟨L, m, fun i => (assign i).choose, z, hm, fun i => (assign i).choose_spec, ?_, ?_⟩
  · intro j u hu
    obtain ⟨c, hc, hj⟩ := hz j
    apply hA c hc u
    exact (dist_triangle _ (point n (z j)) _).trans
      ((add_le_add hu hj).trans (by linarith only [hw, hrw]))
  · rintro u ⟨c, hc, hu⟩
    have ha := hA c hc u (by linarith only [hw, hu])
    have h : marked (Critical.wrap n s u) := ⟨u, rfl, c, hc, hu⟩
    exact ⟨⟨⟨_, ha⟩, fun hL => hL h⟩, rfl⟩

end QuarticField.Comparison
end
