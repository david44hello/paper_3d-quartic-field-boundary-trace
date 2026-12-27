-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.SurfaceL2
public import QuarticField.ReferenceTheorem

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace QuarticField.GridSurface
open SharpEnergy Infrared Surface

variable {D S K : Set Space} {n s : ℕ} {p : Parameters}

/-- In a short chart no shorter periodic displacement is available. -/
theorem position_le_distance (i j : Torus n s)
    (h : dist (position n s i) (position n s j) < (side s : ℝ)/2) :
    dist (position n s i) (position n s j) ≤ Geometry.distance i j := by
  have he : Critical.wrap n s (Critical.coord i - Critical.coord j) = i - j := by
    calc
      _ = Critical.wrap n s (Critical.coord i) - Critical.wrap n s (Critical.coord j) := by
        ext; simp [Critical.wrap]
      _ = _ := by rw [Critical.wrap_coord,Critical.wrap_coord]
  have hs : point n (Critical.coord i - Critical.coord j) ∈ chart s := by
    rw [chart, Metric.mem_ball, dist_zero_right, Recenter.sub, ← dist_eq_norm]
    exact h
  have hu := position_wrap hs
  rw [he] at hu
  rw [position,position,dist_eq_norm,← Recenter.sub,← hu]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro a
  have hz := congrArg (fun v : ℤ => (v:ℝ)) (Int.natCast_natAbs (Critical.coord (i-j) a))
  simp only [Int.cast_abs, Int.cast_natCast] at hz
  rw [point,Real.norm_eq_abs,abs_mul,abs_of_pos (mesh_pos n),← hz]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun t => Geometry.axis (i t - j t)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

private theorem ball_le {A : ℝ}
    (grow : Growth (atoms (position n s) (masses S s n)).total A (mesh n))
    (hA : 0 ≤ A) (i : Torus n s)
    (near : ∀ j ∈ active n s S, dist (position n s i) (position n s j) < (side s : ℝ)/2)
    (t : ℝ) (ht : mesh n ≤ t) :
    ballMass (masses S s n) (fun j => Geometry.distance i j + mesh n) t ≤ A*t^2 := by
  let m := masses S s n
  let E := Metric.ball (position n s i) t
  have hm (j) : 0 ≤ m j := masses_nonneg S s n j
  have hb := grow (position n s i) t ht ((mesh_pos n).trans_le ht)
  have he : (atoms (position n s) m).total E =
      ENNReal.ofReal (∑ j, if position n s j ∈ E then m j else 0) := by
    rw [atoms_total,sum_apply,ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      split <;> first | exact hm _ | exact le_rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply,Measure.dirac_apply,smul_eq_mul,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hm j)]
    by_cases hj : position n s j ∈ E <;> simp [hj]
  have hu := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (sq_nonneg t))).mp (he.ge.trans hb)
  unfold ballMass
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun j _ => ?_).trans hu
  by_cases hj : j ∈ active n s S
  · by_cases h : Geometry.distance i j + mesh n ≤ t
    · have hmem : position n s j ∈ E := Metric.mem_ball.mpr (by
        rw [dist_comm]
        exact (position_le_distance i j (near j hj)).trans_lt (by linarith [mesh_pos n]))
      rw [ite_eq_left h,ite_eq_left hmem]
    · rw [ite_eq_right h]
      split <;> first | exact hm _ | exact le_rfl
  · simp [m,masses_inactive hj]

/-- The estimate holds even with a nonnegative penalty, uniformly in
its strength. Only rows based at active lattice sites are needed. -/
theorem torus_row (hD : BoundedDomain D) (hs : K ⊆ chart s)
    (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (spin : Inputs.PairInequalities) {C : ℝ} (hC : 0 ≤ C)
    (pair : ∀ᶠ n in atTop, PairControl p n s C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ k : ℝ, 0 ≤ k → ∀ i ∈ active n s (frontier D),
      row (masses (frontier D) s n) (torusPair p (masses (frontier D) s n) k) i ≤ H := by
  obtain ⟨A,hA,hg⟩ := masses_growth hD (room.trans (interior_subset.trans hs))
  have hR := zero_le_one.trans (R_one s)
  refine ⟨C * (2*(25*A)*R s),by positivity,?_⟩
  filter_upwards [pair,hg,eventually_active_subset s (frontier_compact hD)
    isOpen_interior room] with n hn gr near
  intro k hk i hi
  let m := masses (frontier D) s n
  let r := fun j => Geometry.distance i j + mesh n
  have hm (j) : 0 ≤ m j := masses_nonneg _ _ _ _
  have ha : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr (j) : mesh n ≤ r j := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hb := linear_sum (m := m) (r := r) (D := 25*A) (mesh_pos n)
    (ha.trans (R_one s)) (by positivity) hr (fun j => diameter i j ha)
    (fun t ht _ => ball_le gr.1 (by positivity) i (fun j hj =>
      small _ (interior_subset (near i hi)) _ (interior_subset (near j hj))) t ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC)
  rw [Finset.mul_sum,row]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : torusPair p m k i j ≤ C / r j :=
    (le_div_iff₀ ((mesh_pos n).trans_le (hr j))).mpr (hn.bound_k spin hm hk i j)
  exact (mul_le_mul_of_nonneg_left he (hm j)).trans_eq (by ring)

/-- Surface data are bounded on S. No extension continuous off S is required. -/
structure Datum (S : Set Space) (b : Space → ℝ) : Prop where
  measurable : Measurable b
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, |b x| ≤ B
  cont : ∀ᵐ x ∂surfaceMeasure S, ContinuousWithinAt b S x

variable {b c : Space → ℝ}

theorem Datum.test (S : Set Space) (f : Test) : Datum S f := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨f.continuous.measurable, ⟨B,(norm_nonneg _).trans (hB 0),fun x _ => by
    simpa only [Real.norm_eq_abs] using hB x⟩,ae_of_all _ fun _ => f.continuous.continuousWithinAt⟩

theorem Datum.sub (hb : Datum S b) (hc : Datum S c) : Datum S (b - c) := by
  obtain ⟨B,hB,h⟩ := hb.bound
  obtain ⟨C,hC,h'⟩ := hc.bound
  refine ⟨hb.measurable.sub hc.measurable,⟨B+C,add_nonneg hB hC,fun x hx =>
    (abs_sub _ _).trans (add_le_add (h x hx) (h' x hx))⟩,?_⟩
  filter_upwards [hb.cont,hc.cont] with x hx hx' using hx.sub hx'

/-- Evaluate the original datum at the Euclidean projection of each site
and weight it by that site's share of surface area. -/
def weights (hS : IsCompact S) (s : ℕ) (b : Space → ℝ) (n : ℕ) (i : Torus n s) :=
  masses S s n i * b (projection n s hS i)

theorem weights_test (hS : IsCompact S) (s : ℕ) (f : Test) :
    weights hS s f = smears hS s f := rfl

def read (hS : IsCompact S) (s : ℕ) (b : Space → ℝ) (n : ℕ) (X : Field) :=
  smear (weights hS s b n) ((RecoverSpin.recover n s).choose X)

theorem read_measurable (hS : IsCompact S) (s : ℕ) (b : Space → ℝ) (n : ℕ) :
    Measurable (read hS s b n) :=
  (show Measurable (smear (weights hS s b n)) by unfold smear; fun_prop).comp
    (RecoverSpin.recover n s).choose_spec.1

theorem read_torus (hS : IsCompact S) (s : ℕ) (b : Space → ℝ) (n : ℕ) (φ) :
    read hS s b n (torusField n s φ) = smear (weights hS s b n) φ := by
  rw [read,(RecoverSpin.recover n s).choose_spec.2 φ]

theorem read_sub (hS : IsCompact S) (s : ℕ) (b c : Space → ℝ) (n : ℕ) (X : Field) :
    read hS s (b-c) n X = read hS s b n X - read hS s c n X := by
  simp only [read,weights,smear,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

def areaSquare (S : Set Space) (b : Space → ℝ) :=
  ∫ x, (b x)^2 ∂surfaceMeasure S

def gridSquare (hS : IsCompact S) (s : ℕ) (b : Space → ℝ) (n : ℕ) :=
  square (masses S s n) (fun i => b (projection n s hS i))

theorem square_limit (hD : BoundedDomain D) (hs : frontier D ⊆ chart s)
    (hb : Datum (frontier D) b) :
    Tendsto (gridSquare (frontier_compact hD) s b) atTop (𝓝 (areaSquare (frontier D) b)) := by
  obtain ⟨B,_,h⟩ := hb.bound
  have hd (x) (hx : x ∈ frontier D) : |(b x)^2| ≤ B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _
  have hc : ∀ᵐ x ∂surfaceMeasure (frontier D), ContinuousWithinAt (fun y => (b y)^2)
      (frontier D) x := hb.cont.mono fun _ hn => hn.pow 2
  have ht := weighted_weak hD hs hd hc (1 : C(Space, ℝ))
  simp only [atoms_eval,one_apply,mul_one,one_mul] at ht
  exact ht

/-- The zero-field estimate is uniform over all choices of site data.
The coefficient comes from the actual torus row. -/
theorem read_bound (hD : BoundedDomain D) (hs : K ⊆ chart s) (room : frontier D ⊆ interior K)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < (side s : ℝ)/2)
    (spin : Inputs.PairInequalities) {C : ℝ} (hC : 0 ≤ C)
    (pair : ∀ᶠ n in atTop, PairControl p n s C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ b : Space → ℝ,
      meanSquare (torusState (FieldTilt.zero p) n s).toMeasure (read (frontier_compact hD) s b n)
        ≤ ENNReal.ofReal (H * gridSquare (frontier_compact hD) s b n) := by
  obtain ⟨H,hH,hr⟩ := torus_row hD hs room small spin hC pair
  refine ⟨H,hH,?_⟩
  filter_upwards [hr] with n hn
  intro b
  let hS := frontier_compact hD
  let m := masses (frontier D) s n
  let v := fun i => b (projection n s hS i)
  let G := base p n s
  have hm (i) : 0 ≤ m i := masses_nonneg _ _ _ _
  have hg (i j) : 0 ≤ G i j := S_nn p spin i j
  have hrow (i) (hi : i ∈ active n s (frontier D)) : row m G i ≤ H := by
    simpa only [m,G,base,torusPair,penalized,zero_mul,add_zero] using hn 0 le_rfl i hi
  have hd : diagonalSum m G v ≤ H * square m v := by
    rw [diagonalSum,square,mul_comm H,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ active n s (frontier D)
    · exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hm i) (sq_nonneg _))
    · simp [m,masses_inactive hi]
  have hnn : 0 ≤ Surface.energy m G v :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hm i) (hm j)) (mul_nonneg (hg i j) (sq_nonneg _))
  have he := energy_identity m (torus_symm p m 0) v
  have he' : Surface.energy m G v = 2 * diagonalSum m G v - 2 * Surface.form m G v := by
    simpa only [G,base,torusPair,penalized,zero_mul,add_zero] using he
  have hf : Surface.form m G v ≤ H * square m v := by linarith only [he',hnn,hd]
  obtain ⟨hi,eq⟩ := second_eq p (weights hS s b n)
  have heq : Infrared.form G (weights hS s b n) (weights hS s b n) = Surface.form m G v := by
    simp only [Infrared.form,corr,Surface.form,Finset.mul_sum,weights,m,v]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [meanSquare,torusState,ProbabilityMeasure.toMeasure_map,
    lintegral_map (((read_measurable hS s b n).eNorm).pow_const 2) (measurable_torusField _ _)]
  simp only [read_torus]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (eq.trans_le (heq.trans_le hf)))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun φ => by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

end QuarticField.GridSurface
end
