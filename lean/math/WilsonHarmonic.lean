import math.WilsonGaussian

/-!
# The one-step inequality for harmonic functions of a field

Let x and y be two copies of a field joined by a positive definite kernel times the Gaussian
weight exp(-b‖Φ x - Φ y‖²/2). Let Ψ have the mean value property for Gaussian noise ω of variance
1/b in every direction, E Ψ(u + ω) = Ψ(u). Then

  E ‖Ψ(Φ x) - Ψ(Φ y)‖² ≤ E (⟪Ψ(Φ x + ω),Ψ(Φ y + ω)⟫ - ⟪Ψ(Φ x),Ψ(Φ y)⟫).

Ordered products of the links along a path that uses no link twice have this mean value property,
since they are affine in each link. The proof expands one square: for each z in the target of Φ,
the vector ∫ w(x) exp(-b‖Φ x - z‖²) (Ψ(2z - Φ x) - Ψ(Φ x)) dx has a nonnegative square, and the
substitution z = n + (Φ x + Φ y)/2 turns the integral over z into the average over ω = 2n.

The noise is written with the unnormalized weight exp(-2b‖n‖²), whose integral is `mass b`.
-/

set_option autoImplicit false

namespace Theory.WilsonHarmonic
open Filter Topology MeasureTheory Real Theory.WilsonTransfer Theory.WilsonFrobenius
  Theory.WilsonGaussian
open scoped InnerProductSpace
noncomputable section

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (V) in
/-- The integral of the unnormalized Gaussian weight. -/
def mass (b : ℝ) : ℝ := ∫ n : V, exp (-(2*b) * ‖n‖^2)

/-- The correlation of Ψ at two points that receive the same noise. -/
def noise (b : ℝ) (Ψ : V → F) (u v : V) : ℝ :=
  ∫ n : V, exp (-(2*b) * ‖n‖^2) * ⟪Ψ (u + (2:ℝ) • n),Ψ (v + (2:ℝ) • n)⟫_ℝ

theorem gauss_int {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Integrable fun n : V => exp (-c * ‖n‖^2 + t * ‖n‖) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := ((c/2 : ℝ) : ℂ))
    (by simpa using hc) 0 0).norm
  have h' : Integrable fun n : V => exp (-(c/2) * ‖n‖^2) := by
    refine h.congr (Eventually.of_forall fun n => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  refine (h'.const_mul (exp (t^2/(2*c)))).mono' (by fun_prop) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  have e : t^2/(2*c) + -(c/2) * ‖n‖^2 - (-c * ‖n‖^2 + t * ‖n‖) = (c * ‖n‖ - t)^2/(2*c) := by
    field_simp
    ring
  have : 0 ≤ (c * ‖n‖ - t)^2/(2*c) := by positivity
  linarith only [e,this]

theorem gauss (b : ℝ) (hb : 0 < b) : Integrable fun n : V => exp (-(2*b) * ‖n‖^2) := by
  simpa using gauss_int (V := V) (c := 2*b) (by positivity) 0

/-- Growth at most exponential. -/
def Tame (C a : ℝ) (Ψ : V → F) : Prop := ∀ u, ‖Ψ u‖ ≤ C * exp (a * ‖u‖)

variable {Ψ : V → F} {C a b : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
theorem shift_bound (h : Tame C a Ψ) (hC : 0 ≤ C) (ha : 0 ≤ a) (u n : V) :
    ‖Ψ (u + (2:ℝ) • n)‖ ≤ C * exp (a * ‖u‖) * exp (2*a * ‖n‖) := by
  refine (h _).trans ?_
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have := norm_add_le u ((2:ℝ) • n)
  rw [norm_smul,Real.norm_two] at this
  nlinarith only [this,ha]

theorem shift_int (h : Tame C a Ψ) (hΨ : Continuous Ψ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b)
    (u : V) : Integrable fun n : V => exp (-(2*b) * ‖n‖^2) • Ψ (u + (2:ℝ) • n) := by
  refine ((gauss_int (V := V) (c := 2*b) (by positivity) (2*a)).const_mul
    (C * exp (a * ‖u‖))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun n => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_add]
  have := mul_le_mul_of_nonneg_left (shift_bound h hC ha u n) (exp_pos (-(2*b) * ‖n‖^2)).le
  linarith only [this]

omit [FiniteDimensional ℝ F] in
theorem pair_int (h : Tame C a Ψ) (hΨ : Continuous Ψ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b)
    (u v : V) : Integrable fun n : V =>
      exp (-(2*b) * ‖n‖^2) * ⟪Ψ (u + (2:ℝ) • n),Ψ (v + (2:ℝ) • n)⟫_ℝ := by
  refine ((gauss_int (V := V) (c := 2*b) (by positivity) (4*a)).const_mul
    ((C * exp (a * ‖u‖)) * (C * exp (a * ‖v‖)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun n => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_add]
  have p := (norm_inner_le_norm (𝕜 := ℝ) (Ψ (u + (2:ℝ) • n)) (Ψ (v + (2:ℝ) • n))).trans
    (mul_le_mul (shift_bound h hC ha u n) (shift_bound h hC ha v n) (norm_nonneg _) (by positivity))
  have s : exp (4*a * ‖n‖) = exp (2*a * ‖n‖) * exp (2*a * ‖n‖) := by rw [← exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_left p (exp_pos (-(2*b) * ‖n‖^2)).le
  rw [s]
  linarith only [this]

/-- The mean value property for the Gaussian weight. -/
def Harmonic (b : ℝ) (Ψ : V → F) : Prop :=
  ∀ u, ∫ n : V, exp (-(2*b) * ‖n‖^2) • Ψ (u + (2:ℝ) • n) = mass V b • Ψ u

/-- The integral over the common point z. -/
theorem center (h : Tame C a Ψ) (hΨ : Continuous Ψ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b)
    (har : Harmonic b Ψ) (x y : V) :
    ∫ z : V, exp (-b * ‖x - z‖^2) * exp (-b * ‖y - z‖^2) *
        ⟪Ψ ((2:ℝ) • z - x) - Ψ x,Ψ ((2:ℝ) • z - y) - Ψ y⟫_ℝ =
      exp (-(b/2) * ‖x - y‖^2) * (noise b Ψ x y - mass V b * ⟪Ψ x,Ψ y⟫_ℝ -
        mass V b * ‖Ψ x - Ψ y‖^2) := by
  rw [← integral_add_right_eq_self _ ((1/2 : ℝ) • (x + y))]
  have e (n : V) : exp (-b * ‖x - (n + (1/2 : ℝ) • (x + y))‖^2) *
      exp (-b * ‖y - (n + (1/2 : ℝ) • (x + y))‖^2) =
        exp (-(b/2) * ‖x - y‖^2) * exp (-(2*b) * ‖n‖^2) := by
    rw [← exp_add,← exp_add]
    have s1 : x - (n + (1/2 : ℝ) • (x + y)) = (1/2 : ℝ) • (x - y) - n := by module
    have s2 : y - (n + (1/2 : ℝ) • (x + y)) = -((1/2 : ℝ) • (x - y) + n) := by module
    rw [s1,s2,norm_neg,norm_sub_sq_real,norm_add_sq_real,norm_smul]
    congr 1
    norm_num
    ring
  have t1 (n : V) : (2:ℝ) • (n + (1/2 : ℝ) • (x + y)) - x = y + (2:ℝ) • n := by module
  have t2 (n : V) : (2:ℝ) • (n + (1/2 : ℝ) • (x + y)) - y = x + (2:ℝ) • n := by module
  simp only [e,t1,t2]
  have g (n : V) : exp (-(b/2) * ‖x - y‖^2) * exp (-(2*b) * ‖n‖^2) *
      ⟪Ψ (y + (2:ℝ) • n) - Ψ x,Ψ (x + (2:ℝ) • n) - Ψ y⟫_ℝ = exp (-(b/2) * ‖x - y‖^2) *
        (exp (-(2*b) * ‖n‖^2) * ⟪Ψ (x + (2:ℝ) • n),Ψ (y + (2:ℝ) • n)⟫_ℝ -
          ⟪Ψ y,exp (-(2*b) * ‖n‖^2) • Ψ (y + (2:ℝ) • n)⟫_ℝ -
          ⟪Ψ x,exp (-(2*b) * ‖n‖^2) • Ψ (x + (2:ℝ) • n)⟫_ℝ +
          exp (-(2*b) * ‖n‖^2) * ⟪Ψ x,Ψ y⟫_ℝ) := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
      real_inner_comm (Ψ (x + (2:ℝ) • n)) (Ψ (y + (2:ℝ) • n)),
      real_inner_comm (Ψ y) (Ψ (y + (2:ℝ) • n))]
    ring
  simp only [g]
  have i1 := pair_int h hΨ hC ha hb x y
  have i2 := (shift_int h hΨ hC ha hb y).const_inner (𝕜 := ℝ) (Ψ y)
  have i3 := (shift_int h hΨ hC ha hb x).const_inner (𝕜 := ℝ) (Ψ x)
  have i4 := (gauss (V := V) b hb).mul_const ⟪Ψ x,Ψ y⟫_ℝ
  have s1 := integral_sub i1 i2
  have s2 := integral_sub (i1.sub i2) i3
  have s3 := integral_add ((i1.sub i2).sub i3) i4
  simp only [Pi.sub_apply] at s2 s3
  rw [integral_const_mul,s3,s2,s1,integral_inner (shift_int h hΨ hC ha hb y),
    integral_inner (shift_int h hΨ hC ha hb x),har y,har x,integral_mul_const,
    inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    norm_sub_sq_real (Ψ x)]
  change _ * (noise b Ψ x y - _ - _ + mass V b * _) = _
  ring

end

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {K : X → X → ℝ} {w : X → ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Φ : X → V} {Ψ : V → F} {C a b : ℝ}

/-- The exponential of a positive definite kernel is positive on vector valued functions. -/
theorem pos (hK : Squares K) {h : X → F} (hh : Continuous h) :
    0 ≤ ∫ p : X × X, ⟪h p.1,h p.2⟫_ℝ * exp (K p.1 p.2) ∂μ.prod μ := by
  let b := stdOrthonormalBasis ℝ F
  have cK := hK.cont
  have s (p : X × X) : ⟪h p.1,h p.2⟫_ℝ * exp (K p.1 p.2) =
      ∑ i, ⟪h p.1,b i⟫_ℝ * ⟪h p.2,b i⟫_ℝ * exp (K p.1 p.2) := by
    rw [← Finset.sum_mul,← b.sum_inner_mul_inner (h p.1) (h p.2)]
    simp only [real_inner_comm (h p.2)]
  simp only [s]
  rw [integral_finsetSum _ fun i _ => compact_int μ (by fun_prop)]
  refine Finset.sum_nonneg fun i _ => ?_
  have c : Continuous fun x => ⟪h x,b i⟫_ℝ := hh.inner continuous_const
  have q := polar_exp μ hK continuous_id continuous_id c c.neg
  simp only [id,Pi.neg_apply,mul_neg,neg_mul,integral_neg] at q
  linarith only [q]

/-- **The one-step inequality.** -/
theorem step (hb : 0 < b) (hw : Continuous w) (hK : Squares K) (hΦ : Continuous Φ)
    (hΨ : Continuous Ψ) (h : Tame C a Ψ) (hC : 0 ≤ C) (ha : 0 ≤ a) (har : Harmonic b Ψ) :
    mass V b * ∫ p, weight b w K Φ p * ‖Ψ (Φ p.1) - Ψ (Φ p.2)‖^2 ∂μ.prod μ ≤
      ∫ p, weight b w K Φ p * (noise b Ψ (Φ p.1) (Φ p.2) -
        mass V b * ⟪Ψ (Φ p.1),Ψ (Φ p.2)⟫_ℝ) ∂μ.prod μ := by
  have cK := hK.cont
  have cW := weight_cont b hw hK hΦ
  let H (z : V) (x : X) : F := (w x * exp (-b * ‖Φ x - z‖^2)) • (Ψ ((2:ℝ) • z - Φ x) - Ψ (Φ x))
  let G (p : X × X) (z : V) : ℝ := ⟪H z p.1,H z p.2⟫_ℝ * exp (K p.1 p.2)
  have cH : Continuous fun q : X × V => H q.2 q.1 := by unfold H; fun_prop
  have cG : Continuous (Function.uncurry G) := by
    have c1 := cH.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd :
      Continuous fun q : (X × X) × V => (q.1.1,q.2))
    have c2 := cH.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous fun q : (X × X) × V => (q.1.2,q.2))
    exact (c1.inner c2).mul (by fun_prop)
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  obtain ⟨E,hE⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : X × X => exp (K p.1 p.2)) (by fun_prop)
  let A := |W| * (2 * C * exp (b * B^2 + a * |B|))
  have bH (z : V) (x : X) : ‖H z x‖ ≤ A * exp (-(b/2) * ‖z‖^2 + 2*a * ‖z‖) := by
    have h1 : |w x| ≤ |W| := (hW x trivial).trans (le_abs_self W)
    have h2 : ‖Φ x‖ ≤ |B| := (hB x trivial).trans (le_abs_self B)
    have h3 : exp (-b * ‖Φ x - z‖^2) ≤ exp (b * B^2 + -(b/2) * ‖z‖^2) := by
      refine exp_le_exp.2 ?_
      have t : ‖z‖ ≤ ‖Φ x - z‖ + |B| := by
        have := norm_sub_norm_le z (Φ x)
        rw [norm_sub_rev] at this
        linarith only [this,h2]
      have t2 : ‖z‖^2 ≤ 2 * ‖Φ x - z‖^2 + 2 * B^2 := by
        have q := pow_le_pow_left₀ (norm_nonneg z) t 2
        nlinarith only [q,sq_nonneg (‖Φ x - z‖ - |B|),sq_abs B]
      nlinarith only [t2,hb]
    have h4 : ‖Ψ ((2:ℝ) • z - Φ x) - Ψ (Φ x)‖ ≤ 2 * C * (exp (a * |B|) * exp (2*a * ‖z‖)) := by
      have u1 := h ((2:ℝ) • z - Φ x)
      have u2 := h (Φ x)
      have n1 : ‖(2:ℝ) • z - Φ x‖ ≤ 2 * ‖z‖ + |B| := by
        have := norm_sub_le ((2:ℝ) • z) (Φ x)
        rw [norm_smul,Real.norm_two] at this
        linarith only [this,h2]
      have v1 : exp (a * ‖(2:ℝ) • z - Φ x‖) ≤ exp (a * |B| + 2*a * ‖z‖) :=
        exp_le_exp.2 (by nlinarith only [n1,ha])
      have v2 : exp (a * ‖Φ x‖) ≤ exp (a * |B| + 2*a * ‖z‖) :=
        exp_le_exp.2 (by nlinarith only [h2,ha,norm_nonneg z,mul_nonneg ha (norm_nonneg z)])
      rw [exp_add] at v1 v2
      have w1 := mul_le_mul_of_nonneg_left v1 hC
      have w2 := mul_le_mul_of_nonneg_left v2 hC
      linarith only [norm_sub_le (Ψ ((2:ℝ) • z - Φ x)) (Ψ (Φ x)),u1,u2,w1,w2]
    have k : ‖H z x‖ = |w x| * exp (-b * ‖Φ x - z‖^2) *
        ‖Ψ ((2:ℝ) • z - Φ x) - Ψ (Φ x)‖ := by
      simp only [H,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [k]
    refine (mul_le_mul (mul_le_mul h1 h3 (exp_pos _).le (abs_nonneg _)) h4 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [A,exp_add]
    ring
  have iG : Integrable (Function.uncurry G) ((μ.prod μ).prod volume) := by
    refine (((gauss_int (V := V) (c := b) hb (4*a)).const_mul (A * A * E)).comp_snd
      (μ.prod μ)).mono' cG.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hA : 0 ≤ A := by positivity
    have q1 := (norm_inner_le_norm (𝕜 := ℝ) (H q.2 q.1.1) (H q.2 q.1.2)).trans
      (mul_le_mul (bH q.2 q.1.1) (bH q.2 q.1.2) (norm_nonneg _) (by positivity))
    have q2 := hE q.1 trivial
    have s : exp (-b * ‖q.2‖^2 + 4*a * ‖q.2‖) = exp (-(b/2) * ‖q.2‖^2 + 2*a * ‖q.2‖) *
        exp (-(b/2) * ‖q.2‖^2 + 2*a * ‖q.2‖) := by rw [← exp_add]; ring_nf
    change ‖⟪H q.2 q.1.1,H q.2 q.1.2⟫_ℝ * exp (K q.1.1 q.1.2)‖ ≤ A * A * E * _
    rw [norm_mul,s]
    refine (mul_le_mul q1 q2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have key (p : X × X) : ∫ z, G p z = weight b w K Φ p * (noise b Ψ (Φ p.1) (Φ p.2) -
      mass V b * ⟪Ψ (Φ p.1),Ψ (Φ p.2)⟫_ℝ) -
        mass V b * (weight b w K Φ p * ‖Ψ (Φ p.1) - Ψ (Φ p.2)‖^2) := by
    have e (z : V) : G p z = w p.1 * w p.2 * exp (K p.1 p.2) *
        (exp (-b * ‖Φ p.1 - z‖^2) * exp (-b * ‖Φ p.2 - z‖^2) *
          ⟪Ψ ((2:ℝ) • z - Φ p.1) - Ψ (Φ p.1),Ψ ((2:ℝ) • z - Φ p.2) - Ψ (Φ p.2)⟫_ℝ) := by
      simp only [G,H,real_inner_smul_left,real_inner_smul_right]
      ring
    simp only [e]
    rw [integral_const_mul,center h hΨ hC ha hb har]
    unfold weight
    ring
  have i0 : Integrable (fun p => ∫ z, G p z) (μ.prod μ) := iG.integral_prod_left
  have i1 : Integrable (fun p : X × X => mass V b * (weight b w K Φ p *
      ‖Ψ (Φ p.1) - Ψ (Φ p.2)‖^2)) (μ.prod μ) := compact_int μ (by fun_prop)
  have i2 : Integrable (fun p : X × X => weight b w K Φ p * (noise b Ψ (Φ p.1) (Φ p.2) -
      mass V b * ⟪Ψ (Φ p.1),Ψ (Φ p.2)⟫_ℝ)) (μ.prod μ) := by
    refine (i0.add i1).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply,key]
    ring
  have z0 : 0 ≤ ∫ p, ∫ z, G p z ∂volume ∂μ.prod μ := by
    rw [integral_integral_swap iG]
    refine integral_nonneg fun z => pos μ hK ?_
    exact cH.comp (Continuous.prodMk_left z)
  simp only [key] at z0
  rw [integral_sub i2 i1,integral_const_mul] at z0
  linarith only [z0]

end

end

end Theory.WilsonHarmonic
