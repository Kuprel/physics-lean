import math.WilsonFrobenius

/-!
# Gaussian domination with a direction that depends on the field

Let x and y be two independent copies of a field, joined by a positive definite kernel times
the Gaussian weight exp(-b‖Φ x - Φ y‖²/2), and put D = Φ x - Φ y. The classical domination
statement says that a constant shift of D lowers the total weight. Here the shift may depend on
the two fields. The result to first order is

  b ∫ ⟪D,f x⟫ ⟪D,f y⟫ ≤ ∫ ⟪f x,f y⟫

for every continuous vector field f (`quadratic`). A constant shift gives a bound for the
fourth moment of D in every direction (`quartic`). The kernel can contain the full weight of
the two halves of a reflection positive system, so only the total weight enters the bounds.
-/

set_option autoImplicit false

namespace Theory.WilsonGaussian
open Filter Topology MeasureTheory Real Theory.WilsonTransfer Theory.WilsonFrobenius
open scoped InnerProductSpace
noncomputable section

/-! ## Two feature maps -/

section
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [TopologicalSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
  {K : Y → Y → ℝ} {u v : X → Y} {F E : X → ℝ}

theorem compact_int {f : X × X → ℝ} (h : Continuous f) : Integrable f (μ.prod μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [IsFiniteMeasure μ] in
theorem three {a b c : X × X → ℝ} (ha : Integrable a (μ.prod μ)) (hb : Integrable b (μ.prod μ))
    (hc : Integrable c (μ.prod μ)) : ∫ p, (a p + b p - 2 * c p) ∂μ.prod μ =
      ∫ p, a p ∂μ.prod μ + ∫ p, b p ∂μ.prod μ - 2 * ∫ p, c p ∂μ.prod μ := by
  have h : Integrable (fun p => a p + b p) (μ.prod μ) := ha.add hb
  rw [integral_sub h (hc.const_mul 2),integral_add ha hb,integral_const_mul]

/-- The square of the difference of two states is not negative. -/
theorem polar (h : Squares K) (hu : Continuous u) (hv : Continuous v) (hF : Continuous F)
    (hE : Continuous E) : 0 ≤ ∫ p : X × X, (F p.1 * F p.2 * K (u p.1) (u p.2) +
      E p.1 * E p.2 * K (v p.1) (v p.2) - 2 * (F p.1 * E p.2 * K (u p.1) (v p.2))) ∂μ.prod μ := by
  induction h with
  | basic f c =>
    let a (x : X) := F x * f (u x)
    let e (x : X) := E x * f (v x)
    have ca : Continuous a := hF.mul (c.comp hu)
    have ce : Continuous e := hE.mul (c.comp hv)
    have i {g k : X → ℝ} (hg : Continuous g) (hk : Continuous k) :
        Integrable (fun p : X × X => g p.1 * k p.2) (μ.prod μ) :=
      compact_int μ ((hg.comp continuous_fst).mul (hk.comp continuous_snd))
    have s : ∫ p : X × X, (F p.1 * F p.2 * (f (u p.1) * f (u p.2)) +
        E p.1 * E p.2 * (f (v p.1) * f (v p.2)) -
          2 * (F p.1 * E p.2 * (f (u p.1) * f (v p.2)))) ∂μ.prod μ =
        ∫ p : X × X, (a p.1 * a p.2 + e p.1 * e p.2 - 2 * (a p.1 * e p.2)) ∂μ.prod μ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [a,e]
      ring
    rw [s,three μ (i ca ca) (i ce ce) (i ca ce),integral_prod_mul,integral_prod_mul,
      integral_prod_mul]
    nlinarith only [sq_nonneg (∫ x, a x ∂μ - ∫ x, e x ∂μ)]
  | @add A B r s ih ik =>
    have c {Q : Y → Y → ℝ} (q : Squares Q) : Integrable (fun p : X × X =>
        F p.1 * F p.2 * Q (u p.1) (u p.2) + E p.1 * E p.2 * Q (v p.1) (v p.2) -
          2 * (F p.1 * E p.2 * Q (u p.1) (v p.2))) (μ.prod μ) := by
      have cQ := q.cont
      exact compact_int μ (by fun_prop)
    refine (add_nonneg ih ik).trans_eq ?_
    rw [← integral_add (c r) (c s)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    ring

/-- The same with the exponential of a positive definite kernel. -/
theorem polar_exp (h : Squares K) (hu : Continuous u) (hv : Continuous v) (hF : Continuous F)
    (hE : Continuous E) : 2 * ∫ p : X × X, F p.1 * E p.2 * exp (K (u p.1) (v p.2)) ∂μ.prod μ ≤
      ∫ p : X × X, F p.1 * F p.2 * exp (K (u p.1) (u p.2)) ∂μ.prod μ +
        ∫ p : X × X, E p.1 * E p.2 * exp (K (v p.1) (v p.2)) ∂μ.prod μ := by
  have cK := h.cont
  let S (g : ℝ → ℝ) (p : X × X) := F p.1 * F p.2 * g (K (u p.1) (u p.2)) +
    E p.1 * E p.2 * g (K (v p.1) (v p.2)) - 2 * (F p.1 * E p.2 * g (K (u p.1) (v p.2)))
  let B (p : X × X) := |F p.1 * F p.2| * exp |K (u p.1) (u p.2)| +
    |E p.1 * E p.2| * exp |K (v p.1) (v p.2)| + 2 * (|F p.1 * E p.2| * exp |K (u p.1) (v p.2)|)
  have t : Tendsto (fun n => ∫ p, S (WilsonTransfer.series n) p ∂μ.prod μ) atTop
      (𝓝 (∫ p, S exp p ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence B (fun n => ?_)
      (compact_int μ (by unfold B; fun_prop)) (fun n => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · have cS := (h.series n).cont
      have q (y z : X → Y) (hy : Continuous y) (hz : Continuous z) :
          Continuous fun p : X × X => WilsonTransfer.series n (K (y p.1) (z p.2)) :=
        cS.comp ((hy.comp continuous_fst).prodMk (hz.comp continuous_snd))
      have x := q u u hu hu
      have y := q v v hv hv
      have z := q u v hu hv
      exact Continuous.aestronglyMeasurable (by unfold S; fun_prop)
    · have q (r s : ℝ) : |r * WilsonTransfer.series n s| ≤ |r| * exp |s| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (series_le n s) (abs_nonneg _)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (q _ _) (q _ _))) ?_)
      rw [abs_mul,abs_two]
      exact mul_le_mul_of_nonneg_left (q _ _) zero_le_two
    have q (r : ℝ) : Tendsto (fun n => WilsonTransfer.series n r) atTop (𝓝 (exp r)) :=
      (series_exp r).tendsto_sum_nat
    exact (((q _).const_mul _).add ((q _).const_mul _)).sub (((q _).const_mul _).const_mul 2)
  have p : 0 ≤ ∫ p, S exp p ∂μ.prod μ :=
    ge_of_tendsto t (Eventually.of_forall fun n => polar μ (h.series n) hu hv hF hE)
  have i : Integrable (fun p : X × X => F p.1 * F p.2 * exp (K (u p.1) (u p.2))) (μ.prod μ) :=
    compact_int μ (by fun_prop)
  have j : Integrable (fun p : X × X => E p.1 * E p.2 * exp (K (v p.1) (v p.2))) (μ.prod μ) :=
    compact_int μ (by fun_prop)
  have k : Integrable (fun p : X × X => F p.1 * E p.2 * exp (K (u p.1) (v p.2))) (μ.prod μ) :=
    compact_int μ (by fun_prop)
  have e : ∫ p, S exp p ∂μ.prod μ =
      ∫ p : X × X, F p.1 * F p.2 * exp (K (u p.1) (u p.2)) ∂μ.prod μ +
        ∫ p : X × X, E p.1 * E p.2 * exp (K (v p.1) (v p.2)) ∂μ.prod μ -
          2 * ∫ p : X × X, F p.1 * E p.2 * exp (K (u p.1) (v p.2)) ∂μ.prod μ := by
    exact three μ i j k
  linarith only [p,e]

end

/-! ## Shifts of a Gaussian weight -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem bell_pair (b : ℝ) (D g : V) : exp (-(b/2) * ‖D+g‖^2) + exp (-(b/2) * ‖D-g‖^2) =
    2 * (exp (-(b/2) * ‖D‖^2) * (exp (-(b/2) * ‖g‖^2) * cosh (b * ⟪D,g⟫_ℝ))) := by
  have p : -(b/2) * (‖D‖^2 + 2 * ⟪D,g⟫_ℝ + ‖g‖^2) =
      -(b/2) * ‖D‖^2 + (-(b/2) * ‖g‖^2 + -(b * ⟪D,g⟫_ℝ)) := by ring
  have m : -(b/2) * (‖D‖^2 - 2 * ⟪D,g⟫_ℝ + ‖g‖^2) =
      -(b/2) * ‖D‖^2 + (-(b/2) * ‖g‖^2 + b * ⟪D,g⟫_ℝ) := by ring
  rw [norm_add_sq_real,norm_sub_sq_real,p,m,cosh_eq]
  simp only [exp_add]
  ring

variable [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X)
  [IsFiniteMeasure μ] {K : X → X → ℝ} {w : X → ℝ} {Φ f : X → V}

/-- The weight of two copies of the field. -/
def weight (b : ℝ) (w : X → ℝ) (K : X → X → ℝ) (Φ : X → V) (p : X × X) : ℝ :=
  w p.1 * w p.2 * exp (K p.1 p.2) * exp (-(b/2) * ‖Φ p.1 - Φ p.2‖^2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] in
theorem weight_cont (b : ℝ) (hw : Continuous w) (hK : Squares K) (hΦ : Continuous Φ) :
    Continuous (weight b w K Φ) := by
  have := hK.cont
  unfold weight
  fun_prop

/-- One sided form of the domination bound. -/
theorem one_sided {b : ℝ} (hb : 0 ≤ b) (hw : Continuous w) (hK : Squares K) (hΦ : Continuous Φ)
    (hf : Continuous f) :
    2 * ∫ p : X × X, w p.1 * w p.2 * exp (K p.1 p.2) *
        exp (-(b/2) * ‖Φ p.1 - Φ p.2 + (f p.1 + f p.2)‖^2) ∂μ.prod μ ≤
      ∫ p : X × X, w p.1 * w p.2 * exp (K p.1 p.2) *
          exp (-(b/2) * ‖Φ p.1 - Φ p.2 + (f p.1 - f p.2)‖^2) ∂μ.prod μ +
        ∫ p : X × X, w p.1 * w p.2 * exp (K p.1 p.2) *
          exp (-(b/2) * ‖Φ p.1 - Φ p.2 - (f p.1 - f p.2)‖^2) ∂μ.prod μ := by
  let Q (p q : X × V) : ℝ := K p.1 q.1 + ⟪p.2,q.2⟫_ℝ
  have hQ : Squares Q := (squares_comp hK continuous_fst).add (squares_inner continuous_snd)
  let u (x : X) : X × V := (x,√b • (Φ x + f x))
  let v (x : X) : X × V := (x,√b • (Φ x - f x))
  have hu : Continuous u := by fun_prop
  have hv : Continuous v := by fun_prop
  let F (y : X → X × V) (x : X) : ℝ := w x * exp (-(1/2) * ‖(y x).2‖^2)
  have h := polar_exp μ hQ hu hv (F := F u) (E := F v) (by unfold F; fun_prop)
    (by unfold F; fun_prop)
  have e (y z : X → X × V) (hy : ∀ x, (y x).1 = x) (hz : ∀ x, (z x).1 = x) (p : X × X)
      (a c : V) (ha : (y p.1).2 = √b • a) (hc : (z p.2).2 = √b • c) :
      F y p.1 * F z p.2 * exp (Q (y p.1) (z p.2)) =
        w p.1 * w p.2 * exp (K p.1 p.2) * exp (-(b/2) * ‖a - c‖^2) := by
    have s : -(b/2) * ‖a - c‖^2 = -(1/2) * ‖√b • a‖^2 + -(1/2) * ‖√b • c‖^2 +
        ⟪√b • a,√b • c⟫_ℝ := by
      rw [norm_sub_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,inner_smul_left,inner_smul_right,
        Real.norm_eq_abs,sq_abs,sq_sqrt hb,conj_trivial,← mul_assoc (√b),mul_self_sqrt hb]
      ring
    simp only [F,Q,hy,hz,ha,hc]
    rw [s,exp_add,exp_add,exp_add]
    ring
  have a1 (p : X × X) := e u v (fun _ => rfl) (fun _ => rfl) p (Φ p.1 + f p.1) (Φ p.2 - f p.2)
    rfl rfl
  have a2 (p : X × X) := e u u (fun _ => rfl) (fun _ => rfl) p (Φ p.1 + f p.1) (Φ p.2 + f p.2)
    rfl rfl
  have a3 (p : X × X) := e v v (fun _ => rfl) (fun _ => rfl) p (Φ p.1 - f p.1) (Φ p.2 - f p.2)
    rfl rfl
  have s1 (p : X × X) : Φ p.1 + f p.1 - (Φ p.2 - f p.2) = Φ p.1 - Φ p.2 + (f p.1 + f p.2) := by
    abel
  have s2 (p : X × X) : Φ p.1 + f p.1 - (Φ p.2 + f p.2) = Φ p.1 - Φ p.2 + (f p.1 - f p.2) := by
    abel
  have s3 (p : X × X) : Φ p.1 - f p.1 - (Φ p.2 - f p.2) = Φ p.1 - Φ p.2 - (f p.1 - f p.2) := by
    abel
  simp only [a1,a2,a3,s1,s2,s3] at h
  exact h

/-- **Gaussian domination.** The shift f x + f y of D costs more than the shift f x - f y. -/
theorem domination {b : ℝ} (hb : 0 ≤ b) (hw : Continuous w) (hK : Squares K) (hΦ : Continuous Φ)
    (hf : Continuous f) :
    ∫ p, weight b w K Φ p * (exp (-(b/2) * ‖f p.1 + f p.2‖^2) *
        cosh (b * ⟪Φ p.1 - Φ p.2,f p.1 + f p.2⟫_ℝ)) ∂μ.prod μ ≤
      ∫ p, weight b w K Φ p * (exp (-(b/2) * ‖f p.1 - f p.2‖^2) *
        cosh (b * ⟪Φ p.1 - Φ p.2,f p.1 - f p.2⟫_ℝ)) ∂μ.prod μ := by
  have cK := hK.cont
  have p := one_sided μ hb hw hK hΦ hf
  have m := one_sided μ hb hw hK hΦ hf.neg
  have s (p : X × X) : Φ p.1 - Φ p.2 + (-f p.1 + -f p.2) = Φ p.1 - Φ p.2 - (f p.1 + f p.2) := by
    abel
  have s' (p : X × X) : Φ p.1 - Φ p.2 + (-f p.1 - -f p.2) = Φ p.1 - Φ p.2 - (f p.1 - f p.2) := by
    abel
  have s'' (p : X × X) : Φ p.1 - Φ p.2 - (-f p.1 - -f p.2) = Φ p.1 - Φ p.2 + (f p.1 - f p.2) := by
    abel
  simp only [Pi.neg_apply,s,s',s''] at m
  have i (g : X × X → V) (hg : Continuous g) : Integrable (fun p : X × X =>
      w p.1 * w p.2 * exp (K p.1 p.2) * exp (-(b/2) * ‖g p‖^2)) (μ.prod μ) :=
    compact_int μ (by fun_prop)
  have e (g : X × X → V) (hg : Continuous g) :
      ∫ p : X × X, w p.1 * w p.2 * exp (K p.1 p.2) *
          exp (-(b/2) * ‖Φ p.1 - Φ p.2 + g p‖^2) ∂μ.prod μ +
        ∫ p : X × X, w p.1 * w p.2 * exp (K p.1 p.2) *
          exp (-(b/2) * ‖Φ p.1 - Φ p.2 - g p‖^2) ∂μ.prod μ =
      2 * ∫ p, weight b w K Φ p * (exp (-(b/2) * ‖g p‖^2) *
        cosh (b * ⟪Φ p.1 - Φ p.2,g p⟫_ℝ)) ∂μ.prod μ := by
    rw [← integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ = 2 * (w p.1 * w p.2 * exp (K p.1 p.2) * exp (-(b/2) * ‖Φ p.1 - Φ p.2‖^2) * _)
    dsimp only
    rw [← mul_add,bell_pair]
    ring
  have ep := e (fun p => f p.1 + f p.2) (by fun_prop)
  have em := e (fun p => f p.1 - f p.2) (by fun_prop)
  linarith only [p,m,ep,em]

/-! ## The two consequences -/

theorem term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x^(2*n) / ((2*n).factorial : ℝ) :=
  div_nonneg (by rw [pow_mul]; positivity) (by positivity)

theorem cosh_low (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have h := hasSum_cosh x
  have a := sum_le_hasSum (Finset.range 2) (fun n _ => term_nonneg x n) h
  simpa [Finset.sum_range_succ] using a

theorem cosh_four (x : ℝ) : x^4/24 ≤ cosh x := by
  have h := hasSum_cosh x
  have a := le_hasSum h 2 (fun n _ => term_nonneg x n)
  norm_num [Nat.factorial] at a
  exact a

theorem low {c s : ℝ} (a : ℝ) (h : s^2*c ≤ 1) :
    1 + s^2*(a^2/2 - c) - s^4*(c*a^2/2) ≤ exp (-(s^2*c)) * cosh (s*a) := by
  have p := one_sub_le_exp_neg (s^2*c)
  have q := cosh_low (s*a)
  have r := mul_le_mul p q (by positivity) (exp_pos _).le
  have e : 0 ≤ 1 - s^2*c := sub_nonneg.mpr h
  nlinarith only [r,e]

theorem high {c s : ℝ} (a : ℝ) (h : |s^2*(a^2/2 - c)| ≤ 1) :
    exp (-(s^2*c)) * cosh (s*a) ≤ 1 + s^2*(a^2/2 - c) + s^4*(a^2/2 - c)^2 := by
  have p := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (s*a)) (exp_pos (-(s^2*c))).le
  have e : -(s^2*c) + (s*a)^2/2 = s^2*(a^2/2 - c) := by ring
  rw [← exp_add,e] at p
  have q := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
  nlinarith only [p,q]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weight_nonneg (b : ℝ) (pw : ∀ x, 0 ≤ w x) (K : X → X → ℝ) (Φ : X → V) (p : X × X) :
    0 ≤ weight b w K Φ p :=
  mul_nonneg (mul_nonneg (mul_nonneg (pw _) (pw _)) (exp_pos _).le) (exp_pos _).le

/-- **Domination with a direction which depends on the field.** -/
theorem quadratic {b : ℝ} (hb : 0 < b) (hw : Continuous w) (pw : ∀ x, 0 ≤ w x) (hK : Squares K)
    (hΦ : Continuous Φ) (hf : Continuous f) :
    ∫ p, weight b w K Φ p * (b * (⟪Φ p.1 - Φ p.2,f p.1⟫_ℝ * ⟪Φ p.1 - Φ p.2,f p.2⟫_ℝ) -
      ⟪f p.1,f p.2⟫_ℝ) ∂μ.prod μ ≤ 0 := by
  let D (p : X × X) := Φ p.1 - Φ p.2
  let gp (p : X × X) := f p.1 + f p.2
  let gm (p : X × X) := f p.1 - f p.2
  let c (g : X × X → V) (p : X × X) : ℝ := b/2 * ‖g p‖^2
  let a (g : X × X → V) (p : X × X) : ℝ := b * ⟪D p,g p⟫_ℝ
  let z (g : X × X → V) (p : X × X) : ℝ := a g p^2/2 - c g p
  have cD : Continuous D := by fun_prop
  have cp : Continuous gp := by fun_prop
  have cm : Continuous gm := by fun_prop
  have cW := weight_cont (V := V) b hw hK hΦ
  have pW := weight_nonneg (V := V) b pw K Φ
  have ca {g : X × X → V} (h : Continuous g) : Continuous (a g) := by unfold a; fun_prop
  have cc {g : X × X → V} (h : Continuous g) : Continuous (c g) := by unfold c; fun_prop
  have cz {g : X × X → V} (h : Continuous g) : Continuous (z g) := by
    have := ca h
    have := cc h
    unfold z
    fun_prop
  -- one constant bounds everything
  let B : C(X × X,ℝ) := ⟨fun p => c gp p + c gp p * a gp p^2/2 + |z gm p| + z gm p^2,by
    have := ca cp
    have := cc cp
    have := cz cm
    fun_prop⟩
  have hc (g : X × X → V) (p : X × X) : 0 ≤ c g p := by positivity
  have hB (p : X × X) : c gp p + c gp p * a gp p^2/2 + |z gm p| + z gm p^2 ≤ ‖B‖ :=
    (le_abs_self _).trans (B.norm_coe_le_norm p)
  set M := ‖B‖ + 1 with hM
  have M1 : 1 ≤ M := by rw [hM]; linarith only [norm_nonneg B]
  let J := ∫ p, weight b w K Φ p * (z gp p - z gm p) ∂μ.prod μ
  let W := ∫ p, weight b w K Φ p ∂μ.prod μ
  have W0 : 0 ≤ W := integral_nonneg pW
  have key {s : ℝ} (h0 : 0 < s) (hs : s^2 * M ≤ 1) : J ≤ 2 * s^2 * M * W := by
    have d := domination μ hb.le hw hK hΦ (hf.const_smul s)
    have l (p : X × X) : weight b w K Φ p * (1 + s^2 * z gp p - s^4 * M) ≤
        weight b w K Φ p * (exp (-(b/2) * ‖(s • f) p.1 + (s • f) p.2‖^2) *
          cosh (b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 + (s • f) p.2⟫_ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pW p)
      have h := hB p
      have x1 : 0 ≤ c gp p * a gp p^2/2 := by have := hc gp p; positivity
      have x2 := hc gp p
      have x3 := abs_nonneg (z gm p)
      have x4 := sq_nonneg (z gm p)
      have y : s^2 * c gp p ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith only [h,x1,x3,x4,hM]) (sq_nonneg s)).trans hs
      have k := low (a gp p) y
      have e1 : -(b/2) * ‖(s • f) p.1 + (s • f) p.2‖^2 = -(s^2 * c gp p) := by
        change -(b/2) * ‖s • f p.1 + s • f p.2‖^2 = -(s^2 * (b/2 * ‖f p.1 + f p.2‖^2))
        rw [← smul_add,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        ring
      have e2 : b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 + (s • f) p.2⟫_ℝ = s * a gp p := by
        change b * ⟪Φ p.1 - Φ p.2,s • f p.1 + s • f p.2⟫_ℝ =
          s * (b * ⟪Φ p.1 - Φ p.2,f p.1 + f p.2⟫_ℝ)
        rw [← smul_add,inner_smul_right]
        ring
      rw [e1,e2]
      refine le_trans ?_ k
      have u : s^4 * (c gp p * a gp p^2/2) ≤ s^4 * M :=
        mul_le_mul_of_nonneg_left (by linarith only [h,x2,x3,x4,hM]) (by positivity)
      simp only [z]
      linarith only [u]
    have r (p : X × X) : weight b w K Φ p * (exp (-(b/2) * ‖(s • f) p.1 - (s • f) p.2‖^2) *
          cosh (b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 - (s • f) p.2⟫_ℝ)) ≤
        weight b w K Φ p * (1 + s^2 * z gm p + s^4 * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (pW p)
      have h := hB p
      have x1 : 0 ≤ c gp p * a gp p^2/2 := by have := hc gp p; positivity
      have x2 := hc gp p
      have x3 := abs_nonneg (z gm p)
      have x4 := sq_nonneg (z gm p)
      have y : |s^2 * (a gm p^2/2 - c gm p)| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
        exact (mul_le_mul_of_nonneg_left (by
          change |z gm p| ≤ M
          linarith only [h,x1,x2,x4,hM]) (sq_nonneg s)).trans hs
      have k := high (a gm p) y
      have e1 : -(b/2) * ‖(s • f) p.1 - (s • f) p.2‖^2 = -(s^2 * c gm p) := by
        change -(b/2) * ‖s • f p.1 - s • f p.2‖^2 = -(s^2 * (b/2 * ‖f p.1 - f p.2‖^2))
        rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        ring
      have e2 : b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 - (s • f) p.2⟫_ℝ = s * a gm p := by
        change b * ⟪Φ p.1 - Φ p.2,s • f p.1 - s • f p.2⟫_ℝ =
          s * (b * ⟪Φ p.1 - Φ p.2,f p.1 - f p.2⟫_ℝ)
        rw [← smul_sub,inner_smul_right]
        ring
      rw [e1,e2]
      refine k.trans ?_
      have u : s^4 * z gm p^2 ≤ s^4 * M :=
        mul_le_mul_of_nonneg_left (by linarith only [h,x1,x2,x3,hM]) (by positivity)
      simp only [z] at u ⊢
      linarith only [u]
    have zp := cz cp
    have zm := cz cm
    have i1 : Integrable (fun p => weight b w K Φ p * (1 + s^2 * z gp p - s^4 * M)) (μ.prod μ) :=
      compact_int μ (by fun_prop)
    have i2 : Integrable (fun p => weight b w K Φ p * (1 + s^2 * z gm p + s^4 * M)) (μ.prod μ) :=
      compact_int μ (by fun_prop)
    have hs' : Continuous (s • f) := hf.const_smul s
    have i3 : Integrable (fun p : X × X => weight b w K Φ p *
        (exp (-(b/2) * ‖(s • f) p.1 + (s • f) p.2‖^2) *
          cosh (b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 + (s • f) p.2⟫_ℝ))) (μ.prod μ) :=
      compact_int μ (by have := continuous_cosh; fun_prop)
    have i4 : Integrable (fun p : X × X => weight b w K Φ p *
        (exp (-(b/2) * ‖(s • f) p.1 - (s • f) p.2‖^2) *
          cosh (b * ⟪Φ p.1 - Φ p.2,(s • f) p.1 - (s • f) p.2⟫_ℝ))) (μ.prod μ) :=
      compact_int μ (by have := continuous_cosh; fun_prop)
    have t := (integral_mono i1 i3 l).trans (d.trans (integral_mono i4 i2 r))
    have v : ∫ p, weight b w K Φ p * (1 + s^2 * z gm p + s^4 * M) ∂μ.prod μ -
        ∫ p, weight b w K Φ p * (1 + s^2 * z gp p - s^4 * M) ∂μ.prod μ =
          s^2 * (2 * s^2 * M * W - J) := by
      rw [← integral_sub i2 i1]
      have q : s^2 * (2 * s^2 * M * W - J) = ∫ p, (2 * s^4 * M * weight b w K Φ p -
          s^2 * (weight b w K Φ p * (z gp p - z gm p))) ∂μ.prod μ := by
        rw [integral_sub (compact_int μ (by fun_prop)) (compact_int μ (by fun_prop)),
          integral_const_mul,integral_const_mul]
        ring
      rw [q]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      ring
    have n : 0 ≤ s^2 * (2 * s^2 * M * W - J) := by linarith only [t,v]
    have := nonneg_of_mul_nonneg_right n (by positivity)
    linarith only [this]
  -- let s tend to zero
  have J0 : J ≤ 0 := by
    by_contra! q
    have M0 : 0 < M := by linarith only [M1]
    let t := min (1/M) (J/(4*M*(W+1)))
    have t0 : 0 < t := lt_min (by positivity) (by positivity)
    have e : (√t)^2 = t := sq_sqrt t0.le
    have k := key (sqrt_pos.mpr t0) (by
      rw [e]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) M0.le).trans_eq (by field_simp))
    rw [e] at k
    have u : 2 * t * M * W ≤ J/2 := by
      have a1 : t * (4*M*(W+1)) ≤ J := by
        have := min_le_right (1/M) (J/(4*M*(W+1)))
        exact (le_div_iff₀ (by positivity)).mp this
      nlinarith only [a1,t0,M0,W0,mul_pos t0 M0]
    linarith only [k,u,q]
  have e : ∫ p, weight b w K Φ p * (b * (⟪Φ p.1 - Φ p.2,f p.1⟫_ℝ * ⟪Φ p.1 - Φ p.2,f p.2⟫_ℝ) -
      ⟪f p.1,f p.2⟫_ℝ) ∂μ.prod μ = J / (2*b) := by
    rw [div_eq_inv_mul,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [z,a,c,gp,gm,D,inner_add_right,inner_sub_right,norm_add_sq_real,norm_sub_sq_real]
    field_simp
    ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg J0 (by positivity)

/-- The fourth moment of D in one direction. -/
theorem quartic {b : ℝ} (hb : 0 < b) (hw : Continuous w) (pw : ∀ x, 0 ≤ w x) (hK : Squares K)
    (hΦ : Continuous Φ) {e : V} (he : ‖e‖ = 1) :
    b^2 * ∫ p, weight b w K Φ p * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4 ∂μ.prod μ ≤
      48 * ∫ p, weight b w K Φ p ∂μ.prod μ := by
  have cW := weight_cont (V := V) b hw hK hΦ
  have pW := weight_nonneg (V := V) b pw K Φ
  have sb : 0 < √b := sqrt_pos.mpr hb
  have d := domination μ hb.le hw hK hΦ (f := fun _ => (1/(2*√b)) • e) continuous_const
  have s : (1/(2*√b)) • e + (1/(2*√b)) • e = (1/√b) • e := by
    rw [← add_smul]
    congr 1
    field_simp
    norm_num
  have n : -(b/2) * ‖(1/√b) • e‖^2 = -(1/2) := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt hb.le]
    field_simp
  simp only [sub_self,s,n,norm_zero,inner_zero_right,mul_zero,cosh_zero] at d
  have z : -(b/2) * (0:ℝ)^2 = 0 := by ring
  rw [z,exp_zero] at d
  simp only [mul_one] at d
  have half : (1/2:ℝ) ≤ exp (-(1/2)) := by linarith only [one_sub_le_exp_neg (1/2 : ℝ)]
  have l (p : X × X) : weight b w K Φ p * (b^2/48 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4) ≤
      weight b w K Φ p * (exp (-(1/2)) * cosh (b * ⟪Φ p.1 - Φ p.2,(1/√b) • e⟫_ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (pW p)
    have k := cosh_four (b * ⟪Φ p.1 - Φ p.2,(1/√b) • e⟫_ℝ)
    have q : (b * ⟪Φ p.1 - Φ p.2,(1/√b) • e⟫_ℝ)^4 = b^2 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4 := by
      have r : (√b)^4 = b^2 := by
        calc (√b)^4 = ((√b)^2)^2 := by ring
          _ = b^2 := by rw [sq_sqrt hb.le]
      rw [inner_smul_right,mul_pow,mul_pow,div_pow,one_pow,r]
      field_simp
    rw [q] at k
    calc b^2/48 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4 = 1/2 * (b^2 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4 / 24) := by ring
      _ ≤ _ := mul_le_mul half k (by positivity) (exp_pos _).le
  have i1 : Integrable (fun p : X × X =>
      weight b w K Φ p * (b^2/48 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4)) (μ.prod μ) :=
    compact_int μ (by fun_prop)
  have i2 : Integrable (fun p : X × X => weight b w K Φ p *
      (exp (-(1/2)) * cosh (b * ⟪Φ p.1 - Φ p.2,(1/√b) • e⟫_ℝ))) (μ.prod μ) :=
    compact_int μ (by have := continuous_cosh; fun_prop)
  have t := (integral_mono i1 i2 l).trans d
  have r : ∫ p, weight b w K Φ p * (b^2/48 * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4) ∂μ.prod μ =
      b^2/48 * ∫ p, weight b w K Φ p * ⟪Φ p.1 - Φ p.2,e⟫_ℝ^4 ∂μ.prod μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    ring
  rw [r] at t
  linarith only [t]

end

end
end Theory.WilsonGaussian
