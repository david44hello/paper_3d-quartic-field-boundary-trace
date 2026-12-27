-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.GridRow
public import QuarticField.PhaseBoundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal BoundedContinuousFunction
namespace QuarticField.GridSurface
open SharpEnergy Infrared CommonTrace

/-- The fixed chart and reference hypotheses for a possibly tilted law T.
The pair bound is the ordinary zero-field bound at this side. -/
structure TraceSetup (p : Parameters) (s : ℕ) (D : Domain) (K : Set Space) (Q T : State) : Prop where
  heat : Heat.LineEstimate
  compact : IsCompact K
  inside : K ⊆ chart s
  room : frontier D.val ⊆ interior K
  small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2
  dom : Inputs.GaussianDomination p
  spin : Inputs.PairInequalities
  bump : Inputs.ChartMoments p
  zero : Reference (FieldTilt.zero p) s Q
  tilted : Reference p s T
  pair : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Surface.PairControl p n s C

variable {p : Parameters} {s : ℕ} {D : Domain} {K : Set Space} {Q T : State}
  {f : ℕ → Test} {γ : TraceMap} {b : Space → ℝ}

theorem setup (h : PhaseInputs p) (heat : Heat.LineEstimate)
    (hk : IsCompact K) (hs : K ⊆ chart s) (room : frontier D.val ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (hq : Reference (FieldTilt.zero p) s Q) (ht : Reference p s T) :
    TraceSetup p s D K Q T := by
  obtain ⟨C,hC,hp⟩ := pair_lemma (p := p) h.pair h.add (h.gaussian p.mass)
    (h.small p.mass) h.dir h.chart s
  exact ⟨heat,hk,hs,room,small,h.gaussian p.mass,h.pair,h.chart,hq,ht,C,hC.le,hp⟩

namespace TraceSetup
variable (h : TraceSetup p s D K Q T)
include h

theorem chart_room : frontier D.val ⊆ chart s :=
  h.room.trans (interior_subset.trans h.inside)

theorem ac : T.toMeasure ≪ Q.toMeasure := by
  obtain ⟨T',he,ht⟩ := FieldTilt.at_field p h.bump h.zero.2
  have eq : T = T' := h.tilted.2.unique ht
  rw [eq,he]
  exact tilted_absolutelyContinuous _ _

theorem row_estimate : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ b : Space → ℝ,
    meanSquare (torusState (FieldTilt.zero p) n s).toMeasure (read (frontier_compact D.property) s b n)
      ≤ ENNReal.ofReal (H * gridSquare (frontier_compact D.property) s b n) := by
  obtain ⟨_,hC,hp⟩ := h.pair
  exact read_bound D.property h.inside h.room h.small h.spin hC hp

/-- A common measurable version on the zero-field and tilted laws, with
square-integrable coordinates under the former. -/
theorem common (dense : DenseOnSurface (frontier D.val) f) :
    ∃ γ : TraceMap, SharpTrace D.val (insert Q {T}) γ ∧
      Carries D.val (insert Q {T}) f γ ∧ ∀ i, MemLp (fun X => γ X i) 2 Q.toMeasure := by
  have hen := smooth_energy (Heat.sampling h.heat h.compact h.inside h.small)
    h.compact h.dom h.spin h.bump h.zero
  obtain ⟨_,_,hc,_,_,hg,hqf⟩ := hen
  choose Y hY hlim using fun i => trace_exists (f := f i) h.zero.2.1 h.compact
    (inter_subset_right.trans h.room) hc hg hqf
  have near : ∀ P ∈ ({T} : Set State), ∃ W, IsOpen W ∧ frontier D.val ⊆ W ∧
      marginal P W ≪ marginal Q W := by
    rintro P (rfl : P = T)
    exact ⟨univ,isOpen_univ,subset_univ _,h.ac.map (measurable_observe _)⟩
  obtain ⟨γ,hγ,carry,eq,_⟩ := exists_common_trace (Y := Y) dense
    (fun i => both_sides D.property.1 (SurfaceGrowth.surface_growth D.property) (f i))
    (fun i U _ g hg => (hlim i U g hg).2) near
  exact ⟨γ,hγ,carry,fun i => (memLp_congr_ae (eq i)).mpr (hY i)⟩

/-- The law of each difference of two coordinates is the weak limit
of the law of the difference on the zero-field lattice. -/
theorem difference_weak (hm : Measurable γ) (carry : Carries D.val (insert Q {T}) f γ)
    (i l : ℕ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ X, g (read (frontier_compact D.property) s (⇑(f i) - ⇑(f l)) n X)
      ∂(torusState (FieldTilt.zero p) n s).toMeasure) atTop
      (𝓝 (∫ X, g (γ X i - γ X l) ∂Q.toMeasure)) := by
  let j : Fin 2 → ℕ := fun a => if a = 0 then i else l
  obtain ⟨_,_,ha⟩ := approximated (p := FieldTilt.zero p) (T := Q) carry hm D.property
    (mem_insert _ _) h.heat h.compact h.inside h.room h.small h.dom h.spin h.bump h.zero
    (Or.inl rfl)
  have h1 : ContinuousObservable (fun _ => 1) :=
    ⟨measurable_const,⟨1,fun _ => by simp⟩,fun _ _ _ _ _ => tendsto_const_nhds⟩
  have hg : Continuous (fun z : Fin 2 → ℝ => g (z 0 - z 1)) :=
    g.continuous.comp ((continuous_apply 0).sub (continuous_apply 1))
  have hw := JointTrace.product h.zero.2 (ha j) h1 hg (M := ‖g‖)
    (fun z => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (z 0 - z 1))
  simp only [one_mul, j, ite_eq_left rfl, ite_eq_right (one_ne_zero : (1:Fin 2) ≠ 0)] at hw
  simp only [read_sub]
  exact hw

/-- The row constant survives the mesh limit on every pair of coordinates. -/
theorem difference_bound (hm : Measurable γ) (carry : Carries D.val (insert Q {T}) f γ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i l,
      meanSquare Q.toMeasure (fun X => γ X i - γ X l) ≤
        ENNReal.ofReal (H * areaSquare (frontier D.val) (⇑(f i) - ⇑(f l))) := by
  obtain ⟨H,hH,hr⟩ := h.row_estimate
  refine ⟨H,hH,fun i l => ?_⟩
  let g := ⇑(f i) - ⇑(f l)
  let P := fun n => torusState (FieldTilt.zero p) n s
  let Z := read (frontier_compact D.property) s g
  let Y := fun X => γ X i - γ X l
  have hz (n) : Measurable (Z n) := read_measurable _ _ _ _
  have hy : Measurable Y :=
    ((measurable_pi_apply i).comp hm).sub ((measurable_pi_apply l).comp hm)
  let μ := fun n => (P n).map (Z n)
  let ν := Q.map Y
  have weak : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro ψ
    rw [show ν = Q.map Y from rfl, ProbabilityMeasure.toMeasure_map,integral_map
      hy.aemeasurable ψ.continuous.aestronglyMeasurable]
    refine (h.difference_weak hm carry i l ψ).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [show μ n = (P n).map (Z n) from rfl, ProbabilityMeasure.toMeasure_map,integral_map
      (hz n).aemeasurable ψ.continuous.aestronglyMeasurable]
  have hg := (Datum.test (frontier D.val) (f i)).sub (Datum.test _ (f l))
  have aux (R : State) (X : Field → ℝ) (hx : Measurable X) :
      meanSquare (R.map X).toMeasure id = meanSquare R.toMeasure X := by
    rw [ProbabilityMeasure.toMeasure_map,meanSquare,lintegral_map (by fun_prop) hx]
    rfl
  rw [← aux Q Y hy]
  refine second_moment_limit weak ((square_limit D.property h.chart_room hg).const_mul H) ?_
  filter_upwards [hr] with n hn
  rw [show μ n = (P n).map (Z n) from rfl,aux _ _ (hz n)]
  exact hn g

end TraceSetup

theorem Datum.integrable_sq {S : Set Space} [IsFiniteMeasure (surfaceMeasure S)]
    (hb : Datum S b) (hS : IsCompact S) :
    Integrable (fun x => (b x)^2) (surfaceMeasure S) := by
  obtain ⟨B,_,h⟩ := hb.bound
  refine Integrable.of_bound (hb.measurable.pow_const 2).aestronglyMeasurable (B^2) ?_
  filter_upwards [AreaSplit.ae_surface hS] with x hx
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _

theorem area_triangle (D : Domain) (hb : Datum (frontier D.val) b) (u v : Test) :
    areaSquare (frontier D.val) (⇑u - ⇑v) ≤
      2 * (areaSquare (frontier D.val) (b - ⇑u) + areaSquare (frontier D.val) (b - ⇑v)) := by
  obtain ⟨_,_,area⟩ := SurfaceGrowth.surface_growth D.property
  have hS := frontier_compact D.property
  have := AreaSplit.finite_surface hS area
  have hu := (hb.sub (Datum.test _ u)).integrable_sq hS
  have hv := (hb.sub (Datum.test _ v)).integrable_sq hS
  unfold areaSquare
  rw [← integral_add hu hv,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hu.add hv).const_mul 2)
    (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (2*b x-u x-v x)]

namespace TraceSetup
variable (h : TraceSetup p s D K Q T)
include h

/-- Mean-square convergence of coordinates for any sequence approaching
the target in area mean square. The version is a Borel function of the
countable trace, constructed by taking an almost surely converging subsequence. -/
theorem coordinate_limit (hm : Measurable γ) (carry : Carries D.val (insert Q {T}) f γ)
    (hi : ∀ i, MemLp (fun X => γ X i) 2 Q.toMeasure) (hb : Datum (frontier D.val) b)
    {j : ℕ → ℕ} (hj : Tendsto (fun n => areaSquare (frontier D.val) (b - ⇑(f (j n))))
      atTop (𝓝 0)) :
    ∃ ψ : Trace → ℝ, Measurable ψ ∧ MemLp (ψ ∘ γ) 2 Q.toMeasure ∧
      Tendsto (fun n => eLpNorm ((fun X => γ X (j n)) - ψ ∘ γ) 2 Q.toMeasure) atTop (𝓝 0) := by
  obtain ⟨H,hH,hr⟩ := h.difference_bound hm carry
  let Z := fun n X => γ X (j n)
  have cross : Tendsto (fun t : ℕ × ℕ => meanSquare Q.toMeasure (fun X => Z t.1 X - Z t.2 X))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have lim := ENNReal.tendsto_ofReal (((hj.comp tendsto_fst).add
      (hj.comp tendsto_snd)).const_mul 2 |>.const_mul H)
    rw [add_zero,mul_zero,mul_zero,ENNReal.ofReal_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => zero_le) fun t => ?_
    exact (hr (j t.1) (j t.2)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (area_triangle D hb _ _) hH))
  obtain ⟨Y,hY,hl⟩ := l2_complete (Z := Z) (fun n => hi (j n)) cross
  obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hl).exists_seq_tendsto_ae
  let ψ := fun t : Trace => limsup (fun n => t (j (a n))) atTop
  have he : ψ ∘ γ =ᵐ[Q.toMeasure] Y := ha.mono fun X hx => hx.limsup_eq
  refine ⟨ψ,Measurable.limsup (fun n => measurable_pi_apply (j (a n))),
    (memLp_congr_ae he).mpr hY,hl.congr' (Eventually.of_forall fun n => ?_)⟩
  exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := Z n)).sub he.symm)

end TraceSetup
end QuarticField.GridSurface
end
