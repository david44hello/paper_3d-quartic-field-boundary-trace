-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Lemma 3.3 for bounded smears continuous area-almost everywhere on the frontier.
public import QuarticField.SurfaceTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridSurface
open Infrared SharpEnergy CommonTrace

variable {S : Set Space} {b : Space → ℝ} {B : ℝ}

/-- Take the infimum of local upper bounds on S. The floor makes this
finite even at ambient points outside the closure of S. -/
private theorem upper_envelope (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B) :
    ∃ u : Space → ℝ, UpperSemicontinuous u ∧
      ∀ x ∈ S, b x ≤ u x ∧ u x ≤ B ∧ (ContinuousWithinAt b S x → u x = b x) := by
  let bounds (x : Space) : Set ℝ := {r | -B ≤ r ∧ ∀ᶠ y in 𝓝 x, y ∈ S → b y ≤ r}
  have top (x : Space) : B ∈ bounds x :=
    ⟨(neg_nonpos.mpr hB).trans hB, Eventually.of_forall fun y hy => (abs_le.mp (hb y hy)).2⟩
  have ne (x : Space) : (bounds x).Nonempty := ⟨B, top x⟩
  have lo (x : Space) : BddBelow (bounds x) := ⟨-B, fun _ hr => hr.1⟩
  refine ⟨fun x => sInf (bounds x), ?_, ?_⟩
  · intro x a ha
    obtain ⟨r, hr, hra⟩ := exists_lt_of_csInf_lt (ne x) ha
    filter_upwards [eventually_eventually_nhds.mpr hr.2] with y hy
    exact (csInf_le (lo y) ⟨hr.1, hy⟩).trans_lt hra
  · intro x hx
    have le : b x ≤ sInf (bounds x) :=
      le_csInf (ne x) fun _ hr => hr.2.self_of_nhds hx
    refine ⟨le, csInf_le (lo x) (top x), fun hc => le_antisymm ?_ le⟩
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    have hm : r ∈ bounds x := ⟨(abs_le.mp (hb x hx)).1.trans hr.le,
      eventually_nhdsWithin_iff.mp ((hc.eventually (gt_mem_nhds hr)).mono fun _ hy => hy.le)⟩
    exact hr'.not_ge (csInf_le (lo x) hm)

/-- Restore arbitrary values at a countable set. On S the result lies
between the original smear and its envelope, which agree at every
relative continuity point of the smear. -/
theorem borel_smear {A : Set Space} (hA : A.Countable) (hB : 0 ≤ B)
    (hb : ∀ x ∈ S, |b x| ≤ B) :
    ∃ c : Space → ℝ, Measurable c ∧ EqOn c b A ∧ (∀ x ∈ S, |c x| ≤ B) ∧
      ∀ x ∈ S, ContinuousWithinAt b S x → c x = b x ∧ ContinuousWithinAt c S x := by
  obtain ⟨u, hu, h⟩ := upper_envelope hB hb
  let c := fun x => if hx : x ∈ A then A.domRestrict b ⟨x, hx⟩
    else (Aᶜ).domRestrict u ⟨x, hx⟩
  let _ : Countable ↥A := hA.to_subtype
  have hm : Measurable c := (measurable_of_countable (A.domRestrict b)).dite
    (show Measurable ((Aᶜ).domRestrict u) from hu.measurable.comp measurable_subtypeVal)
    hA.measurableSet
  have he : EqOn c b A := fun x hx => by simp only [c, dite_eq_left hx]; rfl
  have sandwich (x : Space) (hx : x ∈ S) : b x ≤ c x ∧ c x ≤ u x := by
    by_cases ha : x ∈ A
    · rw [he ha]
      exact ⟨le_rfl, (h x hx).1⟩
    · simp only [c, dite_eq_right ha]
      exact ⟨(h x hx).1, le_rfl⟩
  refine ⟨c, hm, he, fun x hx => abs_le.mpr
    ⟨(abs_le.mp (hb x hx)).1.trans (sandwich x hx).1,
      (sandwich x hx).2.trans (h x hx).2.1⟩, ?_⟩
  intro x hx hc
  have hu' := (h x hx).2.2 hc
  have he' := le_antisymm ((sandwich x hx).2.trans_eq hu') (sandwich x hx).1
  refine ⟨he', ?_⟩
  change Tendsto c (𝓝[S] x) (𝓝 (c x))
  rw [he']
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, hc.eventually (lt_mem_nhds ha)] with y hy hy'
    exact hy'.trans_le (sandwich y hy).1
  · have hup : ∀ᶠ y in 𝓝 x, u y < a := hu x a (hu'.trans_lt ha)
    filter_upwards [eventually_mem_nhdsWithin, hup.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact (sandwich y hy).2.trans_lt hy'

/-- One Borel datum suffices simultaneously for all meshes and all sides.
In particular the lattice laws agree even if a projected site is a
discontinuity of the original smear. -/
theorem borel_surface_datum (hS : IsCompact S) (hB : 0 ≤ B) (hb : ∀ x ∈ S, |b x| ≤ B)
    (hc : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x) :
    ∃ c, Datum S c ∧ c =ᵐ[surfaceMeasure S] b ∧
      (∀ n s i, c (projection n s hS i) = b (projection n s hS i)) ∧
      ∀ s, weights hS s c = weights hS s b := by
  let A := ⋃ n : ℕ, ⋃ s : ℕ, range (projection n s hS)
  have hA : A.Countable :=
    countable_iUnion fun n => countable_iUnion fun s => countable_range (projection n s hS)
  obtain ⟨c, hm, he, hbc, hcc⟩ := borel_smear hA hB hb
  have ha : ∀ᵐ x ∂surfaceMeasure S, c x = b x ∧ ContinuousWithinAt c S x := by
    filter_upwards [AreaSplit.ae_surface hS, hc] with x hx h using hcc x hx h
  have hp (n s : ℕ) (i : Torus n s) : c (projection n s hS i) = b (projection n s hS i) :=
    he (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨s, mem_range_self i⟩⟩)
  refine ⟨c, ⟨hm, ⟨B, hB, hbc⟩, ha.mono fun _ hx => hx.2⟩,
    ha.mono fun _ hx => hx.1, hp, fun s => ?_⟩
  funext n i
  rw [weights, weights, hp]

variable {p : Parameters} {s : ℕ} {D : Domain} {K : Set Space} {Q T : State}
  {f : ℕ → Test} {family : Set State} {γ : TraceMap}

/-- The same smooth approximations work whenever the sampled weights agree. -/
theorem Realizes.congr_weights {c : Space → ℝ} {Y : Field → ℝ} (h : Realizes p s D T c Y)
    (hw : weights (frontier_compact D.property) s c =
      weights (frontier_compact D.property) s b) : Realizes p s D T b Y := by
  have ht := h.tests
  unfold read at ht
  rw [hw] at ht
  exact ⟨h.measurable, ht⟩

/-- Lemma 3.3 for the original pointwise smear, with no measurability
assumption on its values on the exceptional set. -/
theorem TraceSetup.surface_trace_ae (h : TraceSetup p s D K Q T)
    (hT : T ∈ family) (hγ : Measurable γ)
    (carry : Carries D.val family f γ) (dense : DenseOnSurface (frontier D.val) f)
    (hB : 0 ≤ B) (hb : ∀ x ∈ frontier D.val, |b x| ≤ B)
    (hc : ∀ᵐ x ∂surfaceMeasure (frontier D.val), ContinuousWithinAt b (frontier D.val) x) :
    (∃ j : ℕ → ℕ, Tendsto (fun r => eLpNorm (b - ⇑(f (j r))) 2
      (surfaceMeasure (frontier D.val))) atTop (𝓝 0)) ∧
    ∃ ψ : Trace → ℝ, Measurable ψ ∧ Realizes p s D T b (ψ ∘ γ) ∧
      Tendsto (fun n => (periodic p n s).map (layerSmear D s b n)) atTop
        (𝓝 (T.map (ψ ∘ γ))) := by
  obtain ⟨c, hd, he, _, hw⟩ := borel_surface_datum (frontier_compact D.property) hB hb hc
  obtain ⟨C, hC, hbc⟩ := hd.bound
  have hm : Measurable ((frontier D.val).domRestrict c) :=
    hd.measurable.comp measurable_subtypeVal
  obtain ⟨⟨j, hj⟩, ψ, hψ, hy, hl⟩ := h.surface_trace hT hγ carry dense hm hC hbc hd.cont
  refine ⟨⟨j, hj.congr' (Eventually.of_forall fun r =>
    eLpNorm_congr_ae (he.sub EventuallyEq.rfl))⟩, ψ, hψ, hy.congr_weights (hw s), ?_⟩
  unfold layerSmear at hl
  rw [hw s] at hl
  exact hl

/-- Choose each measurable reader before choosing the list or joint test.
The bound may depend on the smear. -/
theorem TraceSetup.extend_ae (h : TraceSetup p s D K Q T)
    (hT : T ∈ family) (hγ : Measurable γ)
    (carry : Carries D.val family f γ) (dense : DenseOnSurface (frontier D.val) f) :
    ∃ ψ : (Space → ℝ) → Trace → ℝ, ∀ b,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ frontier D.val, |b x| ≤ B) →
      (∀ᵐ x ∂surfaceMeasure (frontier D.val), ContinuousWithinAt b (frontier D.val) x) →
      Measurable (ψ b) ∧ Realizes p s D T b (ψ b ∘ γ) := by
  have single (b : Space → ℝ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ frontier D.val, |b x| ≤ B)
      (hc : ∀ᵐ x ∂surfaceMeasure (frontier D.val), ContinuousWithinAt b (frontier D.val) x) :
      ∃ ψ : Trace → ℝ, Measurable ψ ∧ Realizes p s D T b (ψ ∘ γ) := by
    obtain ⟨_, hB, hbb⟩ := hb
    obtain ⟨ψ, hm, hy, _⟩ := (h.surface_trace_ae hT hγ carry dense hB hbb hc).2
    exact ⟨ψ, hm, hy⟩
  choose! ψ hm hy using single
  exact ⟨ψ, fun b hb hc => ⟨hm b hb hc, hy b hb hc⟩⟩

/-- Joint convergence with the bulk field for all finite lists of bounded,
area-almost-everywhere continuous smears, including product observables. -/
theorem TraceSetup.bounded_joint_ae (h : TraceSetup p s D K Q T)
    (hT : T ∈ family) (hγ : Measurable γ)
    (carry : Carries D.val family f γ) (dense : DenseOnSurface (frontier D.val) f) :
    ∃ ψ : (Space → ℝ) → Trace → ℝ, ∀ {d : ℕ} (g : Fin d → Space → ℝ),
      (∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ frontier D.val, |g i x| ≤ B) →
      (∀ i, ∀ᵐ x ∂surfaceMeasure (frontier D.val), ContinuousWithinAt (g i) (frontier D.val) x) →
      (∀ i, Measurable (ψ (g i)) ∧ Realizes p s D T (g i) (ψ (g i) ∘ γ)) ∧
      (∀ H : Field → (Fin d → ℝ) → ℝ, JointTrace.JointObservable H →
        (∀ R ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ X z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
          dist z w ≤ δ → |H X z - H X w| ≤ ε) →
        Tendsto (fun n => ∫ φ, H (torusField n s φ) (fun i => layerSmear D s (g i) n φ)
          ∂(periodic p n s).toMeasure) atTop
          (𝓝 (∫ X, H X (fun i => ψ (g i) (γ X)) ∂T.toMeasure))) ∧
      ∀ F : Field → ℝ, ContinuousObservable F → ∀ G : (Fin d → ℝ) → ℝ, Continuous G →
        ∀ M : ℝ, (∀ z, |G z| ≤ M) →
        Tendsto (fun n => ∫ φ, F (torusField n s φ) * G (fun i => layerSmear D s (g i) n φ)
          ∂(periodic p n s).toMeasure) atTop
          (𝓝 (∫ X, F X * G (fun i => ψ (g i) (γ X)) ∂T.toMeasure)) := by
  obtain ⟨ψ, hψ⟩ := h.extend_ae hT hγ carry dense
  refine ⟨ψ, ?_⟩
  intro d g hb hc
  have hr (i : Fin d) := hψ (g i) (hb i) (hc i)
  let Z : Field → Fin d → ℝ := fun X i => ψ (g i) (γ X)
  exact ⟨hr, fun _ hH hu => bounded_joint (Z := Z) h.tilted (fun i => (hr i).2) hH hu,
    fun _ hf _ hg _ hM => bounded_product (Z := Z) h.tilted (fun i => (hr i).2) hf hg hM⟩

end QuarticField.GridSurface
end
