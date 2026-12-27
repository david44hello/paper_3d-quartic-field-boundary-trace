-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.JetPatch
public import QuarticField.JetDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Patch
open TopologicalSpace
set_option synthInstance.maxHeartbeats 100000

scoped instance dualSecond (d : ℕ) : SecondCountableTopology (Dual d) :=
  secondCountable_dual_subspace (space d)

abbrev Profiles := ∀ d : ℕ, Dual d

def profile (X : SobolevField) : Profiles := fun d => read d X

/-- All tests seen on two closed balls give the same value. -/
def compatible : Set Profiles :=
  {a | ∀ (f : Test) (d e : ℕ) (hd : f ∈ tests d) (he : f ∈ tests e),
    a d (entry d ⟨f,hd⟩) = a e (entry e ⟨f,he⟩)}

theorem closed : IsClosed compatible := by
  simp only [compatible,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply _).clm_apply continuous_const)
    ((continuous_apply _).clm_apply continuous_const)

theorem profile_mem (X : SobolevField) : profile X ∈ compatible :=
  fun f d e hd he => by simp [profile]

theorem large_ball {K : Set Space} (hk : IsCompact K) :
    ∃ d : ℕ, K ⊆ Metric.closedBall 0 (d:ℝ) := by
  obtain ⟨r,h⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨d,hd⟩ := exists_nat_gt r
  exact ⟨d,h.trans (Metric.closedBall_subset_closedBall hd.le)⟩

theorem located (f : Test) : ∃ d, f ∈ tests d :=
  large_ball f.hasCompactSupport

def evaluate (a : Profiles) (f : Test) : ℝ :=
  a (located f).choose (entry _ ⟨f,(located f).choose_spec⟩)

theorem evaluate_eq (a : ↥compatible) (f : Test) {d : ℕ} (hf : f ∈ tests d) :
    evaluate a.val f = a.val d (entry d ⟨f,hf⟩) :=
  a.property f _ _ (located f).choose_spec hf

theorem evaluate_continuous (f : Test) : Continuous (fun a => evaluate a f) :=
  (continuous_apply (located f).choose).clm_apply continuous_const

theorem local_eval (a : ↥compatible) : LocallyHMinus3 (evaluate a.val) := by
  refine ⟨?_,?_,?_⟩
  · intro f g
    obtain ⟨d,hd⟩ := large_ball (f.hasCompactSupport.isCompact.union g.hasCompactSupport.isCompact)
    have hf : f ∈ tests d := Set.subset_union_left.trans hd
    have hg : g ∈ tests d := Set.subset_union_right.trans hd
    rw [evaluate_eq a _ ((tests d).add_mem hf hg),evaluate_eq a f hf,evaluate_eq a g hg]
    change a.val d (entryLinear d (⟨f,hf⟩ + ⟨g,hg⟩)) = _
    rw [map_add,map_add]
    rfl
  · intro c f
    obtain ⟨d,hf⟩ := located f
    rw [evaluate_eq a _ ((tests d).smul_mem c hf),evaluate_eq a f hf]
    change a.val d (entryLinear d (c • (⟨f,hf⟩ : ↥(tests d)))) = _
    rw [map_smul,map_smul]
    rfl
  · intro K hk
    obtain ⟨d,hd⟩ := large_ball hk
    refine ⟨‖a.val d‖,norm_nonneg (a.val d),fun f hf g hg => ?_⟩
    have hu : f ∈ tests d := Subset.trans hf hd
    have hv : g ∈ tests d := Subset.trans hg hd
    rw [evaluate_eq a f hu,evaluate_eq a g hv,← map_sub,← Real.norm_eq_abs,dist_eq_norm]
    exact (a.val d).le_opNorm _

def decode (a : ↥compatible) : SobolevField := ⟨evaluate a.val,local_eval a⟩

def encode (X : SobolevField) : ↥compatible := ⟨profile X,profile_mem X⟩

theorem decode_encode (X : SobolevField) : decode (encode X) = X := by
  apply Subtype.ext
  funext f
  exact read_entry _ _ ⟨f,(located f).choose_spec⟩

theorem encode_decode (a : ↥compatible) : encode (decode a) = a := by
  apply Subtype.ext
  funext d
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := entry_surjective d v
  exact (read_entry d (decode a) f).trans (evaluate_eq a f.val f.property)

theorem decoded_convergence {u : ℕ → ↥compatible} {a : ↥compatible}
    (h : Tendsto u atTop (𝓝 a)) :
    LocalConvergence (fun n => (decode (u n)).val) (decode a).val := by
  apply (convergence (fun n => decode (u n)) (decode a)).mpr
  intro d
  have he (b : ↥compatible) : read d (decode b) = b.val d :=
    congrFun (congrArg Subtype.val (encode_decode b)) d
  simp only [he]
  exact ((continuous_apply d).comp continuous_subtypeVal).continuousAt.tendsto.comp h

/-- All observables in the local weak convergence definition become
continuous on the closed compatible subspace. -/
theorem decode_continuous {F : Field → ℝ} (hf : ContinuousObservable F) :
    Continuous (fun a => F (decode a).val) := by
  apply continuous_iff_seqContinuous.mpr
  intro u a hu
  exact hf.2.2 _ _ (fun n => (decode (u n)).property) (decode a).property (decoded_convergence hu)

end Patch

end QuarticField
end
