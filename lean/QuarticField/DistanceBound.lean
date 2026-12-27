-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.TorusCross
public import QuarticField.BoxSequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Comparison
open Split Buffered
variable {p : Parameters}

/-- The small dyadic radius depends on the physical width, never on the
size of the torus or the number of covering cubes. -/
theorem choose_scale (ext : Layer.Extremum p) (thin : Layer.ThinBoxes p)
    (ins : Layer.Insertion p) {w : ℝ} (hw : 0 < w) :
    ∃ k, mesh k ≤ w/20 ∧ 8*mesh k ≤ 1/4 ∧
      ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, Layer.Four p k n B := by
  obtain ⟨k,hk,hw',hr⟩ := ((Layer.four_integrals ext thin ins).and
    ((Cut.mesh_small.eventually (gt_mem_nhds (by positivity : 0 < w/20))).and
      (Cut.mesh_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))))).exists
  exact ⟨k,hw'.le,by linarith,hk⟩

/-- The conditional expectations needed in the local domination and the
surface cost arguments, from the finite spin and thin-cube inputs. -/
theorem fixed_distance (spin : Inputs.SpinInequalities) (ext : Layer.Extremum p)
    (thin : Layer.ThinBoxes p) (ins : Layer.Insertion p) : FixedDistance p := by
  intro w hw hw'
  obtain ⟨k,hwk,hr,B,hb,hfour⟩ := choose_scale ext thin ins hw
  obtain ⟨d,hcover⟩ := piece_cover hw hw' (mesh_pos k) hwk
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨d*(Real.log 4+B),by positivity,?_⟩
  filter_upwards [hcover,partition_bound spin hr hb hfour d, Cut.small_field p.field,
    eventually_ge_atTop k, Cut.mesh_small.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hcov hpart hp hk hn
  intro s A C ha F hf hF ho y hy y' hy'
  obtain ⟨L,m,part,z,hm,hi,hz,hl⟩ := hcov s A C ha
  have center (i : Out L) : ‖point n (offset (z (part i)) i.val.val)‖ ≤ mesh k := by
    obtain ⟨u,hu,hd⟩ := hi i
    rw [← hu]
    exact offset_wrap_le hr hn.le hd
  refine marked_marginal A L p n (Laplace.constant n s p.field) (Cut.bonds_symm _)
    (fun i j => no_edge hr hn.le hk (center i) (away (hz (part i)) j).le)
    ?_ hf hF ?_ y hy y' hy'
  · intro x hx x' hx' v hv v' hv'
    exact hpart s A L _ (torus_cap (g := fun _ => p.field) (fun _ => hp)) m C.card part z
      hm center x hx x' hx' v hv v' hv' (fun i j _ => away (hz i) j)
  · intro φ ψ h
    apply ho
    intro u hu
    obtain ⟨i,he⟩ := hl u hu
    rw [← he]
    exact h i

end Comparison

end QuarticField
end
