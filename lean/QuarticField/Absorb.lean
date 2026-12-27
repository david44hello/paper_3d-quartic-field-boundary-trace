-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Infrared

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Infrared
open Finset
variable {I : Type} [Fintype I] {G W V J : I → I → ℝ} {a H A F D : ℝ}

def loss (A H F D : ℝ) := D + 4 * (A + (8*(A+1)+F)*H)

theorem product_estimate {g v w B t : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (ht : 0 < t) (h : g ≤ w+B) :
    g*v ≤ (w^2+v^2)/2 + (B/t)*v^2 + t*g := by
  rcases le_total v t with he|he
  · linarith only [mul_le_mul_of_nonneg_left he hg, sq_nonneg w, sq_nonneg v,
      mul_nonneg (div_nonneg hb ht.le) (sq_nonneg v)]
  have he' : B*v ≤ B/t*v^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hb hv)]
  linarith only [he', mul_le_mul_of_nonneg_right h hv, sq_nonneg (v-w), mul_nonneg ht.le hg]

theorem corr_bound {B : ℝ} {q v : I → ℝ} (x : I)
    (ha : 0 < a) (hA : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (hg : ∀ i, 0 ≤ G x i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, G x i ≤ W x i + B)
    (hχ : a * (∑ i, G x i) ≤ H)
    (hw : a * (∑ i, W x i ^ 2) ≤ A) (h2 : a * (∑ i, v i ^ 2) ≤ A)
    (hq : ∀ j, q j ≤ a*(v j + F)) :
    corr G x q ≤ A + B/8 + (8*(A+1)+F)*H := by
  let t := 8*(A+1)
  have ht : 0 < t := by unfold t; positivity
  have he (i) : G x i * q i ≤
      a*((W x i^2 + v i^2)/2 + (B/t) * v i^2 + (t+F)*G x i) := by
    refine (mul_le_mul_of_nonneg_left (hq i) (hg i)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith only [product_estimate (hg i) (hv i) hb ht (h i)]
  refine (sum_le_sum fun i _ => he i).trans ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_div]
  have hbt : B/t * A ≤ B/8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ht (by norm_num)]
    unfold t; linarith
  have h3 := mul_le_mul_of_nonneg_left hχ (add_nonneg ht.le hf)
  have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hb ht.le)
  change _ ≤ A + B/8 + (t+F)*H
  linarith only [hw,h2,hbt,h3,h4]

def residual (J : I → I → ℝ) (v : I → ℝ) (x : I) := charge x - L J v

/-- Conditions on a family of local test potentials. The residual
may have a singular part proportional to the test itself. -/
structure TestBounds (J G V W : I → I → ℝ) (a H A F D : ℝ) : Prop where
  volume : 0 < a
  susceptibility : ∀ x, a * (∑ i, G x i) ≤ H
  nonneg : ∀ x i, 0 ≤ V x i
  majorant : ∀ x i, V x i ≤ W x i
  symm : ∀ x i, W x i = W i x
  square : ∀ x, a * (∑ i, W x i^2) ≤ A
  diagonal : ∀ x, V x x ≤ G x x + D
  error : ∀ x i, residual J (V x) x i ∈ Set.Icc 0 (a*(V x i+F))

theorem TestBounds.improve (test : TestBounds J G V W a H A F D) (dom : Dominated J G)
    (sym : ∀ i j, G i j = G j i) (nn : ∀ i j, 0 ≤ G i j) (hA : 0 ≤ A) (hf : 0 ≤ F)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x i, G x i ≤ W x i + B) (x y : I) :
    G x y ≤ (V x y + V y x)/2 + loss A H F D + B/2 := by
  let q := fun i => residual J (V i) i
  have he (i j) : corr G i (q j) ≤ A + B/8 + (8*(A+1)+F)*H := by
    have ht : a * (∑ z, V j z ^ 2) ≤ A :=
      (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        pow_le_pow_left₀ (test.nonneg _ _) (test.majorant _ _) _) test.volume.le).trans (test.square j)
    exact corr_bound i test.volume hA hb hf (nn i) (test.nonneg j) (h i)
      (test.susceptibility i) (test.square i) ht (fun z => (test.error j z).2)
  have hn (i j) : 0 ≤ q i j := (test.error i j).1
  have eq : L J (V x+V y) + (q x + q y) = charge x + charge y := by
    rw [L_add]
    unfold q residual
    abel
  have ht := two_sites dom sym nn x y (V x + V y) (q x + q y) (fun i => add_nonneg (test.nonneg _ _) (test.nonneg _ _))
    (fun i => add_nonneg (hn _ _) (hn _ _)) eq
  rw [corr_add, corr_add, Pi.add_apply, Pi.add_apply] at ht
  unfold loss
  linarith only [ht, test.diagonal x, test.diagonal y, he x x, he x y, he y x, he y y]

theorem TestBounds.compare (test : TestBounds J G V W a H A F D) (dom : Dominated J G)
    (sym : ∀ i j, G i j = G j i) (nn : ∀ i j, 0 ≤ G i j) (hA : 0 ≤ A)
    (hh : 0 ≤ H) (hf : 0 ≤ F) (hd : 0 ≤ D) (x y : I) :
    G x y ≤ (V x y + V y x)/2 + 2 * loss A H F D := by
  let M := loss A H F D
  have hm : 0 ≤ M := by unfold M loss; positivity
  let d := fun z : I × I => G z.1 z.2 - W z.1 z.2
  obtain ⟨⟨u,v⟩,_,hmax⟩ :=
    Finset.exists_max_image Finset.univ d ⟨(x,y),Finset.mem_univ _⟩
  let B := max (G u v - W u v) 0
  have hb : 0 ≤ B := le_max_right _ _
  have h (i j) : G i j ≤ W i j + B :=
    sub_le_iff_le_add'.mp ((hmax (i,j) (Finset.mem_univ _)).trans (le_max_left _ _))
  have hi := test.improve dom sym nn hA hf hb h
  have hu := test.majorant v u
  rw [test.symm v u] at hu
  have hB : B ≤ 2*M := by
    rcases le_total (G u v - W u v) 0 with ht|ht
    · rw [show B = 0 from max_eq_right ht]; positivity
    · have h0 : B = G u v - W u v := max_eq_left ht
      unfold M; linarith only [h0,hi u v,hu,test.majorant u v]
  unfold M at hB
  linarith only [hi x y,hB]

end Infrared

end QuarticField
end
