-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceExtension

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridSurface
open SharpEnergy Infrared CommonTrace

variable {p : Parameters} {s : ℕ} {D : Domain} {K : Set Space} {Q T : State}
  {f : ℕ → Test} {γ : TraceMap} {b : Space → ℝ}

theorem measure_of_ac {P R : State} (hac : P.toMeasure ≪ R.toMeasure)
    {Z : ℕ → Field → ℝ} {Y : Field → ℝ} (hm : ∀ n, Measurable (Z n))
    (h : TendstoInMeasure R.toMeasure Z atTop Y) :
    TendstoInMeasure P.toMeasure Z atTop Y := by
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n => (hm n).aestronglyMeasurable]
  intro a ha
  obtain ⟨u,hu,he⟩ := (h.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨u,hu,hac.ae_le he⟩

namespace TraceSetup
variable (h : TraceSetup p s D K Q T)
include h

/-- The zero-field mean-square difference tends to zero in the required
order of limits. The smears use the actual area split on every mesh. -/
theorem grid_l2 (hb : Datum (frontier D.val) b)
    {j : ℕ → ℕ} (hj : Tendsto (fun r => areaSquare (frontier D.val) (b - ⇑(f (j r))))
      atTop (𝓝 0)) :
    let hS := frontier_compact D.property
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      meanSquare (torusState (FieldTilt.zero p) n s).toMeasure
        (read hS s (b - ⇑(f (j r))) n) ≤ ENNReal.ofReal η := by
  intro hS η hη
  obtain ⟨H,_,hr⟩ := h.row_estimate
  have h0 := hj.const_mul H
  rw [mul_zero] at h0
  filter_upwards [h0.eventually_lt_const hη] with r hd
  have h1 := (square_limit D.property h.chart_room (hb.sub (Datum.test _ (f (j r))))).const_mul H
  filter_upwards [hr,h1.eventually_lt_const hd] with n hn hsmall
  exact (hn _).trans (ENNReal.ofReal_le_ofReal hsmall.le)

theorem grid_probability (hb : Datum (frontier D.val) b)
    {j : ℕ → ℕ} (hj : Tendsto (fun r => areaSquare (frontier D.val) (b - ⇑(f (j r))))
      atTop (𝓝 0)) :
    let hS := frontier_compact D.property
    ∀ d : ℝ, 0 < d → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
      (torusState p n s).toMeasure.real {X | d < |read hS s b n X -
        read hS s (f (j r)) n X|} ≤ ε := by
  intro hS d hd ε he
  obtain ⟨δ,hδ,hac⟩ := FieldTilt.uniform_ac h.bump h.zero he
  have hp := probability_two_limits
    (P := fun n => (torusState (FieldTilt.zero p) n s).toMeasure)
    (R := fun r n => read hS s (b - ⇑(f (j r))) n)
    (fun _ _ => (read_measurable _ _ _ _).aemeasurable)
    (h.grid_l2 hb hj) d hd δ hδ
  filter_upwards [hp] with r hr
  filter_upwards [hr,hac] with n hn ha
  apply ha
  apply ENNReal.toReal_le_of_le_ofReal hδ.le
  refine (measure_mono ?_).trans hn
  intro X hx
  change d ≤ |read hS s (b - ⇑(f (j r))) n X|
  rw [read_sub]
  exact (show d < _ from hx).le

/-- The Borel function of trace coordinates works also with any supplied
trace carrying this family under T. It is obtained by a zero-field
mean-square limit and the two versions agree under T. -/
theorem trace_probability {family : Set State} (hT : T ∈ family)
    (hm : Measurable γ) (carry : Carries D.val family f γ)
    (dense : DenseOnSurface (frontier D.val) f) (hb : Datum (frontier D.val) b)
    {j : ℕ → ℕ} (hj : Tendsto (fun r => areaSquare (frontier D.val) (b - ⇑(f (j r))))
      atTop (𝓝 0)) :
    ∃ ψ : Trace → ℝ, Measurable ψ ∧
      TendstoInMeasure T.toMeasure (fun r X => γ X (j r)) atTop (ψ ∘ γ) := by
  obtain ⟨γ₀,hγ₀,c₀,hi⟩ := h.common dense
  obtain ⟨ψ,hψ,_,hl⟩ := h.coordinate_limit hγ₀.1 c₀ hi hb hj
  have he : γ =ᵐ[T.toMeasure] γ₀ := by
    have h1 : Carries D.val {T} f γ :=
      fun i U hu u ha P hp => carry i U hu u ha P (by rwa [mem_singleton_iff.mp hp])
    exact h1.unique (fun i U hu u ha P hp =>
      c₀ i U hu u ha P (mem_insert_of_mem _ hp)) (mem_singleton T)
      (fun i => both_sides D.property.1 (SurfaceGrowth.surface_growth D.property)
        (f i) _ (Or.inl rfl))
  have h0 := measure_of_ac h.ac (Z := fun r X => γ₀ X (j r))
    (fun r => (measurable_pi_apply _).comp hγ₀.1)
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hl)
  refine ⟨ψ,hψ,?_⟩
  have hm' (r) : Measurable (fun X => γ X (j r)) := (measurable_pi_apply _).comp hm
  rw [exists_seq_tendstoInMeasure_atTop_iff fun r => (hm' r).aestronglyMeasurable]
  intro a ha
  obtain ⟨c,hc,hlim⟩ := (h0.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨c,hc,?_⟩
  filter_upwards [hlim,he] with X hx heq
  simp only [Function.comp_apply,heq]
  exact hx

end TraceSetup

section Comparison
variable {μ : Measure Field} [IsProbabilityMeasure μ]
  {X Y Z : Field → ℝ} {a b' d ε : ℝ}

private theorem probability_add (ha : a + b' < d)
    (hxy : μ.real {x | a < |X x - Y x|} ≤ ε/2)
    (hyz : μ.real {x | b' < |Y x - Z x|} ≤ ε/2) :
    μ.real {x | d ≤ |X x - Z x|} ≤ ε := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hxy hyz).trans_eq (add_halves ε)))
  intro x hx
  change a < |X x - Y x| ∨ b' < |Y x - Z x|
  by_contra! hn
  exact (not_lt_of_ge (show d ≤ _ from hx))
    (((abs_sub_le _ _ _).trans (add_le_add hn.1 hn.2)).trans_lt ha)

private theorem probability_of_limit {u : ℕ → Field → ℝ}
    (h : TendstoInMeasure μ u atTop Y) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ r in atTop, μ.real {X | d < |u r X - Y X|} ≤ ε := by
  filter_upwards [(tendstoInMeasure_iff_measureReal_norm.mp h d hd).eventually_lt_const he]
    with r hr
  exact (measureReal_mono (fun x hx => (show d < |u r x - Y x| from hx).le)).trans hr.le

end Comparison

namespace TraceSetup
variable (h : TraceSetup p s D K Q T)
include h

/-- Choose one bulk smear for each approximating coordinate with error
probability and error threshold both at most the auxiliary mesh. This
choice is made before the lattice mesh is sent to zero. -/
theorem choose_smear {family : Set State} (hT : T ∈ family) (carry : Carries D.val family f γ)
    {U W : Set Space} (hu : U = D.val ∨ U = exterior D.val)
    (ho : IsOpen W) (hw : frontier D.val ⊆ W) (i r : ℕ) :
    ∃ v : Test, v ∈ regionTests (U ∩ W) ∧
      T.toMeasure.real {X | mesh r < |X v - γ X i|} ≤ mesh r ∧
      ∀ᶠ n in atTop, (torusState p n s).toMeasure.real
        {X | mesh r < |read (frontier_compact D.property) s (f i) n X - X v|} ≤ mesh r := by
  obtain ⟨u,hg⟩ := both_sides D.property.1 (SurfaceGrowth.surface_growth D.property) (f i) U hu
  have hsm := smears_smooths D.property h.heat h.compact h.inside h.room h.small hg
  have hlim := probability_of_limit (carry i U hu u hg T hT) (mesh_pos r) (mesh_pos r)
  have hgrid := tilted_probability h.compact h.dom h.spin h.bump h.zero hsm
    (read (frontier_compact D.property) s (f i))
    (read_measurable _ _ _) (read_torus _ _ _) _ (mesh_pos r) _ (mesh_pos r)
  obtain ⟨l,hl,hl',hl''⟩ := (hlim.and ((hg.2.1 W ho (inter_subset_right.trans hw)).and hgrid)).exists
  exact ⟨u l,subset_inter (hg.1 l) hl',hl,hl''⟩

/-- Approximation by genuine smooth bulk tests from a prescribed side,
with support in any prescribed neighborhood, for bounded data continuous
almost everywhere with respect to the surface area. -/
theorem approximate {family : Set State} (hT : T ∈ family)
    (hm : Measurable γ) (carry : Carries D.val family f γ)
    (dense : DenseOnSurface (frontier D.val) f) (hb : Datum (frontier D.val) b) :
    ∃ ψ : Trace → ℝ, Measurable ψ ∧ ∀ U, U = D.val ∨ U = exterior D.val →
      ∀ W, IsOpen W → frontier D.val ⊆ W → ∃ u : ℕ → Test,
        (∀ r, u r ∈ regionTests (U ∩ W)) ∧
        TendstoInMeasure T.toMeasure (fun r X => X (u r)) atTop (ψ ∘ γ) ∧
        ∀ d : ℝ, 0 < d → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ n in atTop,
          (torusState p n s).toMeasure.real {X |
            d < |read (frontier_compact D.property) s b n X - X (u r)|} ≤ ε := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth D.property
  obtain ⟨B,hB,hb'⟩ := hb.bound
  obtain ⟨j,_,hj,_⟩ := dense_l2 (frontier_compact D.property) area dense hB hb' hb.measurable hb.cont
  have ht : Tendsto (fun r => areaSquare (frontier D.val) (b - ⇑(f (j r)))) atTop (𝓝 0) := hj
  obtain ⟨ψ,hψ,hlim⟩ := h.trace_probability hT hm carry dense hb ht
  refine ⟨ψ,hψ,?_⟩
  intro U hu W ho hw
  choose u hu' h1 h2 using fun r => h.choose_smear hT carry hu ho hw (j r) r
  refine ⟨u,hu',?_,?_⟩
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro d hd
    apply tendsto_order.mpr
    refine ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg,?_⟩
    intro ε he
    filter_upwards [probability_of_limit hlim (half_pos hd) (half_pos (half_pos he)),
      Cut.mesh_small.eventually_lt_const (half_pos hd),
      Cut.mesh_small.eventually_lt_const (half_pos (half_pos he))] with r hr ha hb
    have h3 := probability_add (X := fun X => X (u r)) (Y := fun X => γ X (j r))
      (Z := ψ ∘ γ) (ε := ε/2) (a := mesh r) (b' := d/2) (d := d)
      (by linarith only [ha]) ((h1 r).trans hb.le) hr
    simpa only [Real.norm_eq_abs] using h3.trans_lt (half_lt_self he)
  · intro d hd ε he
    filter_upwards [h.grid_probability hb ht _ (half_pos hd) _ (half_pos he),
      Cut.mesh_small.eventually_lt_const (half_pos hd),
      Cut.mesh_small.eventually_lt_const (half_pos he)] with r hr ha hb
    filter_upwards [hr,h2 r] with n hn hn'
    have h3 := probability_add (X := read (frontier_compact D.property) s b n)
      (Y := read (frontier_compact D.property) s (f (j r)) n) (Z := fun X => X (u r))
      (a := d/2) (b' := mesh r) (d := d) (ε := ε) (by linarith only [ha]) hn (hn'.trans hb.le)
    exact (measureReal_mono (fun X hx => (show d < _ from hx).le)).trans h3

end TraceSetup
end QuarticField.GridSurface
end
