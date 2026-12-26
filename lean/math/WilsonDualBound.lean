import math.WilsonDual

/-!
# The moments of a walk with a bounded current

Let the current m be bounded by δ. Then the mean of exp⟨η,S_T⟩ over the vectors η with |η| ≤ ϑ is
at most exp(1 + 12(ϑδ)²T) for ϑδ ≤ 1 (`dual_bound`, `size_bound`). On a fixed part of the ball
⟨η,S⟩ ≥ ϑ|S|/4 (`ball_lower`). So |S_T|/(4δ√T) has a bounded exponential moment (`exp_bound`), and
the norm of S_T in L^p is at most C p √T δ (`moment_bound`). The constant depends only on the
dimension.
-/

set_option autoImplicit false

namespace Theory.WilsonDual
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonField Theory.WilsonCarrier
open Theory.WilsonBinary Theory.WilsonWeighted Theory.WilsonSize
open scoped InnerProductSpace
noncomputable section

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E} {ϑ δ : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem push_neg (c : Cocycle a A m) (κ : Space G E a) : push c (-κ) = -push c κ :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => neg_mul _ _)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_cross (c : Cocycle a A m) (φ : C(ℝ,ℝ)) (y : (Cell → G) × E) :
    (weight c φ).1 (cross a A y) = φ (-⟪y.2,m y.1⟫_ℝ) := by
  change φ ⟪A y.1 y.2,m (turnSlab a 1 y.1)⟫_ℝ = _
  rw [c.turnm,inner_neg_right,LinearIsometryEquiv.inner_map_map]

/-- The even part of the exponential weight. -/
abbrev even (c : Cocycle a A m) : Space G E a := weight c ⟨Real.cosh,Real.continuous_cosh⟩

/-- The odd part of the exponential weight. -/
abbrev odd (c : Cocycle a A m) : Space G E a := weight c ⟨Real.sinh,Real.continuous_sinh⟩

theorem even_adj (h : Limit R ν β P) (c : Cocycle a A m) (F H : Space G E a) :
    form h ϑ (push c (even c) F) H = form h ϑ F (push c (even c) H) :=
  push_adj h c (fun y => by
    rw [weight_cross]
    exact Real.cosh_neg _) F H

theorem odd_adj (h : Limit R ν β P) (c : Cocycle a A m) (F H : Space G E a) :
    form h ϑ (push c (odd c) F) H = -form h ϑ F (push c (odd c) H) := by
  rw [push_adj h c (μ := -odd c) (fun y => by
    rw [weight_cross]
    exact Real.sinh_neg _) F H,push_neg,LinearMap.neg_apply,map_neg]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem split_exp (c : Cocycle a A m) :
    push c (weight c ⟨Real.exp,Real.continuous_exp⟩) = push c (even c) + push c (odd c) := by
  rw [← push_add]
  congr 1
  exact Subtype.ext (funext fun y => (Real.cosh_add_sinh _).symm)

/-- **The exponential moments of a walk.** -/
theorem dual_bound (h : Limit R ν β P) (c : Cocycle a A m) (hδ : ∀ x, ‖m x‖ ≤ δ) (ϑ0 : 0 ≤ ϑ)
    (T : ℕ) : ∫ y, Real.exp ⟪y.2,walk a A m T y.1⟫_ℝ ∂pair E P ϑ ≤
      (Real.cosh (ϑ*δ) + Real.sinh (ϑ*δ)) * (Real.cosh (ϑ*δ)^2 + 5 * Real.sinh (ϑ*δ)^2)^(T/2) *
        (pair E P ϑ).real Set.univ := by
  have := h.prob
  have near (y : (Cell → G) × E) (hy : ‖y.2‖ ≤ ϑ) : |⟪y.2,m y.1⟫_ℝ| ≤ ϑ*δ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy (hδ _) (norm_nonneg _) ϑ0)
  have p0 : 0 ≤ ϑ*δ := mul_nonneg ϑ0 ((norm_nonneg _).trans (hδ 1))
  have b1 (y : (Cell → G) × E) (hy : ‖y.2‖ ≤ ϑ) : |(even c).1 y| ≤ Real.cosh (ϑ*δ) := by
    change |Real.cosh ⟪y.2,m y.1⟫_ℝ| ≤ _
    rw [abs_of_pos (Real.cosh_pos _),Real.cosh_le_cosh,abs_of_nonneg p0]
    exact near y hy
  have b2 (y : (Cell → G) × E) (hy : ‖y.2‖ ≤ ϑ) : |(odd c).1 y| ≤ Real.sinh (ϑ*δ) := by
    change |Real.sinh ⟪y.2,m y.1⟫_ℝ| ≤ _
    rw [Real.abs_sinh,Real.sinh_le_sinh]
    exact near y hy
  have w := weighted (B := form h ϑ) (form_symm h) (form_pos h) (even_adj h c) (odd_adj h c)
    (Real.one_le_cosh _) (Real.sinh_nonneg_iff.mpr p0)
    (fun F => ⟨_,fun n => (form_le h _).trans (push_grow h c b1 F n)⟩)
    (fun F => ⟨_,fun n => (form_le h _).trans (push_grow h c b2 F n)⟩) one one T
  rw [← split_exp] at w
  have e1 : form h ϑ (one : Space G E a) one = (pair E P ϑ).real Set.univ := by
    rw [form_apply]
    change ∫ y, (1:ℝ) * 1 ∂pair E P ϑ = _
    rw [mul_one,integral_const,smul_eq_mul,mul_one]
  have e2 : form h ϑ (one : Space G E a)
      (((push c (weight c ⟨Real.exp,Real.continuous_exp⟩))^T) one) =
        ∫ y, Real.exp ⟪y.2,walk a A m T y.1⟫_ℝ ∂pair E P ϑ := by
    rw [form_apply]
    refine congrArg _ (funext fun y => ?_)
    rw [tilt_pow]
    exact one_mul _
  rw [e2,e1,Real.mul_self_sqrt measureReal_nonneg] at w
  exact (le_abs_self _).trans w

end

/-! ## The size of the walk -/

/-- The factor of T steps. -/
theorem size_bound {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (T : ℕ) :
    (Real.cosh t + Real.sinh t) * (Real.cosh t^2 + 5 * Real.sinh t^2)^(T/2) ≤
      Real.exp (1 + 12 * (t^2 * T)) := by
  have s0 := Real.sinh_nonneg_iff.mpr t0
  have s1 : Real.sinh t ≤ 2*t := by
    have e1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg t0]))).2
    have e2 := Real.add_one_le_exp (-t)
    rw [Real.sinh_eq]
    nlinarith only [e1,e2,t0,t1]
  have s2 : Real.cosh t^2 + 5 * Real.sinh t^2 ≤ Real.exp (24 * t^2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Real.cosh_sq]
    nlinarith only [s0,s1]
  have k : ((T/2 : ℕ) : ℝ) ≤ T/2 := Nat.cast_div_le
  calc _ ≤ Real.exp t * Real.exp (24 * t^2)^(T/2) := by
        rw [Real.cosh_add_sinh]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s2 _) (Real.exp_pos _).le
    _ = Real.exp (t + (T/2 : ℕ) * (24 * t^2)) := by rw [← Real.exp_natCast_mul,← Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [t1,mul_le_mul_of_nonneg_right k (sq_nonneg t)]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ϑ : ℝ}

open Module in
/-- **A fixed part of the ball sees the size of S.** -/
theorem ball_lower (ϑ0 : 0 ≤ ϑ) (S : E) :
    (ball E ϑ).real Set.univ * (1/4)^finrank ℝ E * Real.exp (ϑ * ‖S‖ / 4) ≤
      ∫ η, Real.exp ⟪η,S⟫_ℝ ∂ball E ϑ := by
  have S0 := norm_nonneg S
  let b : E := (ϑ/2 * ‖S‖⁻¹) • S
  have n1 : ‖S‖⁻¹ * ‖S‖ ≤ 1 := inv_mul_le_one
  have nb : ‖b‖ ≤ ϑ/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    nlinarith only [n1,ϑ0]
  have ib : ⟪b,S⟫_ℝ = ϑ/2 * ‖S‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    rcases S0.eq_or_lt with z | z
    · rw [← z]
      ring
    · field_simp
  have sub : Metric.closedBall b (ϑ/4) ⊆ Metric.closedBall (0:E) ϑ := fun η hη => by
    rw [mem_closedBall_iff_norm] at hη
    rw [mem_closedBall_zero_iff]
    have t := norm_add_le (η - b) b
    rw [sub_add_cancel] at t
    linarith only [t,hη,nb,ϑ0]
  have low (η : E) (hη : η ∈ Metric.closedBall b (ϑ/4)) :
      Real.exp (ϑ * ‖S‖ / 4) ≤ Real.exp ⟪η,S⟫_ℝ := by
    rw [mem_closedBall_iff_norm] at hη
    have t := (abs_le.mp (abs_real_inner_le_norm (η - b) S)).1
    rw [inner_sub_left,ib] at t
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [t,mul_le_mul_of_nonneg_right hη S0]
  have ce : Continuous fun η : E => Real.exp ⟪η,S⟫_ℝ := by fun_prop
  have i (x : E) (r : ℝ) : IntegrableOn (fun η : E => Real.exp ⟪η,S⟫_ℝ) (Metric.closedBall x r)
      volume := ce.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  have v : volume.real (Metric.closedBall b (ϑ/4)) =
      (ball E ϑ).real Set.univ * (1/4)^finrank ℝ E := by
    rw [ball,measureReal_restrict_apply_univ,Measure.addHaar_real_closedBall _ _ (by positivity),
      Measure.addHaar_real_closedBall _ _ ϑ0,show ϑ/4 = ϑ * (1/4) by ring,mul_pow]
    ring
  rw [← v]
  refine (setIntegral_ge_of_const_le (Metric.isClosed_closedBall).measurableSet
    (isCompact_closedBall _ _).measure_lt_top.ne low (i _ _)).trans ?_
  exact setIntegral_mono_set (i _ _) (Filter.Eventually.of_forall fun η => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall sub)

end

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E} {δ : ℝ}

open Module in
/-- **An exponential moment of the size of a walk.** -/
theorem exp_bound (h : Limit R ν β P) (c : Cocycle a A m) (δ0 : 0 < δ) (hδ : ∀ x, ‖m x‖ ≤ δ)
    {T : ℕ} (hT : 1 ≤ T) : ∫ x, Real.exp (‖walk a A m T x‖ / (4 * (δ * √T))) ∂P ≤
      4^finrank ℝ E * Real.exp 13 := by
  have := h.prob
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have r1 : 1 ≤ √(T:ℝ) := Real.one_le_sqrt.mpr T1
  have r0 : 0 < √(T:ℝ) := zero_lt_one.trans_le r1
  have r2 : √(T:ℝ)^2 = T := Real.sq_sqrt (by positivity)
  let ϑ := (δ * √T)⁻¹
  have ϑ0 : 0 < ϑ := by positivity
  have p : ϑ * δ = (√T)⁻¹ := by
    simp only [ϑ]
    field_simp
  let V := (ball E ϑ).real Set.univ
  have V0 : 0 < V := by
    simp only [V]
    rw [ball,measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 ϑ0).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have cw := c.walk_cont T
  have cy : Continuous fun y : (Cell → G) × E => Real.exp ⟪y.2,walk a A m T y.1⟫_ℝ :=
    Real.continuous_exp.comp (continuous_snd.inner (cw.comp continuous_fst))
  have i := pair_int (P := P) (ϑ := ϑ) cy
  have up := dual_bound h c hδ ϑ0.le T
  have sz := size_bound (t := ϑ*δ) (by positivity) (by rw [p]; exact inv_le_one_of_one_le₀ r1) T
  have e13 : 1 + 12 * ((ϑ*δ)^2 * T) = 13 := by
    rw [p,inv_pow,r2,inv_mul_cancel₀ (by positivity)]
    norm_num
  rw [e13] at sz
  have total : (pair E P ϑ).real Set.univ = V := by
    rw [pair,← Set.univ_prod_univ,measureReal_prod_prod,probReal_univ,one_mul]
  rw [total] at up
  have low : V * (1/4)^finrank ℝ E * ∫ x, Real.exp (‖walk a A m T x‖ / (4 * (δ * √T))) ∂P ≤
      ∫ y, Real.exp ⟪y.2,walk a A m T y.1⟫_ℝ ∂pair E P ϑ := by
    unfold pair at i ⊢
    rw [integral_prod _ i,← integral_const_mul]
    refine integral_mono (cont_int P (by fun_prop)) i.integral_prod_left fun x => ?_
    refine (le_of_eq ?_).trans (ball_lower ϑ0.le (walk a A m T x))
    dsimp only [V]
    congr 2
    simp only [ϑ]
    field_simp
  have k := low.trans (up.trans (mul_le_mul_of_nonneg_right sz V0.le))
  have q : (0:ℝ) < (1/4)^finrank ℝ E := by positivity
  have e : (4:ℝ)^finrank ℝ E * (1/4)^finrank ℝ E = 1 := by rw [← mul_pow]; norm_num
  refine le_of_mul_le_mul_left ?_ (mul_pos V0 q)
  refine k.trans_eq ?_
  linear_combination (-(Real.exp 13 * V)) * e

open Module in
/-- **The moments of a walk with a bounded current.** -/
theorem moment_bound (h : Limit R ν β P) (c : Cocycle a A m) (δ0 : 0 < δ) (hδ : ∀ x, ‖m x‖ ≤ δ)
    {p : ℕ} (hp : 1 ≤ p) (T : ℕ) :
    Small P p (walk a A m T) (4 * (4^finrank ℝ E * Real.exp 13) * p * √T * δ) := by
  have := h.prob
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact (Small.zero.of_eq fun x => rfl).mono (by positivity)
  have cw := c.walk_cont T
  have r0 : 0 < √(T:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  let K : ℝ := 4^finrank ℝ E * Real.exp 13
  have K1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (by norm_num))
  let r := 4 * (δ * √T)
  have r1 : 0 < r := by positivity
  refine (Small.iff_integral hp).mpr ⟨by positivity,(cont_int P cw).aestronglyMeasurable,
    cont_int P (by fun_prop),?_⟩
  have point (x : Cell → G) : ‖walk a A m T x‖^p ≤
      (p.factorial * r^p) * Real.exp (‖walk a A m T x‖ / r) := by
    have t := Real.pow_div_factorial_le_exp (x := ‖walk a A m T x‖ / r) (by positivity) p
    rw [div_pow,div_div,div_le_iff₀ (by positivity)] at t
    refine t.trans_eq ?_
    ring
  calc ∫ x, ‖walk a A m T x‖^p ∂P
      ≤ ∫ x, (p.factorial * r^p) * Real.exp (‖walk a A m T x‖ / r) ∂P :=
        integral_mono (cont_int P (by fun_prop)) (cont_int P (by fun_prop)) point
    _ ≤ (p.factorial * r^p) * K := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (exp_bound h c δ0 hδ hT) (by positivity)
    _ ≤ (p^p * r^p) * K^p := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (le_self_pow₀ K1 (by omega)) (by positivity) (by positivity)
        exact_mod_cast p.factorial_le_pow
    _ = _ := by
        rw [← mul_pow,← mul_pow]
        congr 1
        simp only [r,K]
        ring

end

end
end Theory.WilsonDual
