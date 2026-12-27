-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.LocalPrediction
public import QuarticField.CorePatch
public import QuarticField.RoundDomain
public import QuarticField.FixedPinsResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace GridPatch
open GridSurface PinGradient FixedPinsResponse CorePatch Threshold Denoise
variable {p : Parameters} {D : Set Space} {E : Domain} {s R d : ℕ}
  {f : ℕ → Test} {F : Field → ℝ} {b : Bool} {v : ℕ → Field → ℝ}

/-- A function of the layer pins whose coordinate oscillations vanish
outside the cube, with the required mass factor inside. -/
def Sensitive (E : Domain) (s R : ℕ) (C : ℝ) (n : ℕ) (V : Field → ℝ) : Prop :=
  let m := masses (frontier E.val) s n
  ∃ G : (Fixed m → ℝ) → ℝ, (∀ y, |G y| ≤ 1) ∧
    CoordLip G (pinCost (cube n R) m C) ∧
    ∀ φ, V (torusField n s φ) = G (fun i => φ i.val)

/-- At each tolerance use finitely many surface smears. The list is
independent of the sensitive function. The noise-averaged predictor may
depend on the function and mesh. -/
def Admits (p : Parameters) (E : Domain) (s R M : ℕ) (u : Fin d → Test) : Prop :=
  (∀ i, tsupport (u i) ⊆ Metric.ball 0 ((R:ℝ)+6)) ∧
    ∀ (C : ℝ), 0 ≤ C → C ≤ M → ∀ v : ℕ → Field → ℝ,
      (∀ᶠ n in atTop, Sensitive E s R C n (v n)) →
      ∃ (g : ℕ → Vec d → ℝ) (L : ℝ), (∀ n z, |g n z| ≤ 1) ∧
        (∀ n x y, dist (g n x) (g n y) ≤ L * dist x y) ∧
        ∀ᶠ n in atTop, (∫ φ, (v n (torusField n s φ) -
          g n (fun i => Infrared.smear (smears (frontier_compact E.property) s (u i) n) φ))^2
          ∂(periodic p n s).toMeasure) ≤ 1/((M:ℝ)+1)

def LocalAverages (p : Parameters) : Prop :=
  ∀ (E : Domain) (R : ℕ), 0 < R → (frontier E.val).Nonempty →
    ∀ᶠ t in atTop, ∀ M : ℕ, ∃ (d : ℕ) (u : Fin d → Test), Admits p E (refIndex t) R M u

def Contains (p : Parameters) (E : Domain) (s R : ℕ) (f : ℕ → Test) : Prop :=
  ∀ M : ℕ, ∃ (d : ℕ) (j : Fin d → ℕ), Admits p E s R M (fun i => f (j i))

theorem varying_of_lists (ag : Agrees D E R) (lists : Contains p E s R f)
    {C : ℝ} (hc : 0 ≤ C) (hv : ∀ᶠ n in atTop, Sensitive E s R C n (v n)) :
    Varying p D E s f v := by
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (max C (1/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hM
  have hε : 1/((M:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < (M:ℝ)+1)]
    linarith only [(div_lt_iff₀ he).mp h₂,he]
  obtain ⟨d,j,supp,est⟩ := lists M
  obtain ⟨g,L,bg,hg,h⟩ := est C hc h₁.le v hv
  refine ⟨d,j,g,L,ag.shared supp,bg,hg,?_⟩
  exact h.mono fun n hn => hn.trans hε

theorem choose_lists (localize : LocalAverages p) (E : ℕ → Domain) :
    ∃ f : ℕ → Test, (∀ S, DenseOnSurface S f) ∧
      ∀ R : ℕ, 0 < R → (frontier (E R).val).Nonempty →
        ∀ᶠ t in atTop, Contains p (E R) (refIndex t) R f := by
  let idx := ℕ × ℕ × ℕ
  let P (x : idx) := ∃ d : ℕ, ∃ u : Fin d → Test, Admits p (E x.1) (refIndex x.2.1) x.1 x.2.2 u
  have step (x : idx) : ∃ d : ℕ, ∃ u : Fin d → Test,
      P x → Admits p (E x.1) (refIndex x.2.1) x.1 x.2.2 u := by
    by_cases hx : P x
    · obtain ⟨l,u,h⟩ := hx
      exact ⟨l,u,fun _ => h⟩
    · exact ⟨0,Fin.elim0,fun h => (hx h).elim⟩
  choose l u spec using step
  obtain ⟨g,hg,h⟩ := all_tests (fun z : Σ x : idx, Fin (l x) => u z.1 z.2)
  refine ⟨g,hg,fun R hR hne => ?_⟩
  filter_upwards [localize (E R) R hR hne] with t ht
  intro M
  let x : idx := (R,t,M)
  choose j hj using fun i : Fin (l x) => h ⟨x,i⟩
  refine ⟨l x,j,?_⟩
  rw [show (fun i => g (j i)) = u x from funext hj]
  exact spec x (ht M)

/-- Empty auxiliary frontier. A function of no active spins is a constant
on the entire reference configuration space. -/
theorem varying_empty (p : Parameters) (D : Set Space) (f : ℕ → Test)
    (he : frontier E.val = ∅) {C : ℝ}
    (hv : ∀ᶠ n in atTop, Sensitive E s R C n (v n)) : Varying p D E s f v := by
  let g := fun (n : ℕ) (_ : Vec 0) => max (-1) (min 1 (v n (torusField n s 0)))
  intro ε hε
  refine ⟨0,Fin.elim0,g,0,fun i => Fin.elim0 i,?_,?_,?_⟩
  · intro n z
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · intro n x y
    simp [g]
  filter_upwards [hv] with n hn
  obtain ⟨G,hb,_,h⟩ := hn
  have hempty (i : Fixed (masses (frontier E.val) s n)) : False := by
    apply i.property
    apply masses_inactive
    rintro ⟨x,hx,_⟩
    rw [he] at hx
    exact hx
  have eq (φ : Torus n s → ℝ) (y : Vec 0) : v n (torusField n s φ) = g n y := by
    simp only [g,h]
    have hh := abs_le.mp (hb (fun i => (0 : Torus n s → ℝ) i.val))
    rw [min_eq_right hh.2,max_eq_right hh.1]
    exact congrArg G (funext fun i => (hempty i).elim)
  have hz (φ : Torus n s → ℝ) : v n (torusField n s φ) =
      g n (JointPredictor.gridVector (frontier_compact E.property) s f Fin.elim0 n φ) := eq φ 0
  simp only [hz,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
  exact hε.le

end GridPatch

end QuarticField
end
