import math.WilsonFiniteGap
import math.EuclideanWordSample

/-!
# The transfer operator of a lattice slice on square-integrable functions

A strictly positive continuous kernel on a compact slice acts on L². A symmetric kernel
that is positive on real continuous functions gives a positive operator. A positive
eigenfunction bounds the norm of the operator by its eigenvalue. Continuous functions with
values in [0,1] act by multiplication as positive contractions.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kernel
open WilsonTransfer

section Real
variable {X : Type} [TopologicalSpace X]

/-- A real continuous function viewed as a complex one. -/
def cplx (u : C(X,ℝ)) : C(X,ℂ) :=
  ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩

def rePart (f : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
def imPart (f : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩

theorem split (f : C(X,ℂ)) : f = cplx (rePart f) + Complex.I • cplx (imPart f) := by
  ext x
  apply Complex.ext <;> simp [cplx, rePart, imPart]

theorem cplx_smul (c : ℝ) (u : C(X,ℝ)) : cplx (c • u) = (c : ℂ) • cplx u := by
  ext x
  simp [cplx]

theorem cplx_mul (u v : C(X,ℝ)) : cplx (u * v) = cplx u * cplx v := by
  ext x
  simp [cplx]

theorem cplx_sub (u v : C(X,ℝ)) : cplx (u - v) = cplx u - cplx v := by
  ext x
  simp [cplx]

theorem norm_cplx [CompactSpace X] (u : C(X,ℝ)) : ‖cplx u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  change ‖((u x : ℝ) : ℂ)‖ ≤ ‖u‖
  rw [Complex.norm_real]
  exact u.norm_coe_le_norm x

end Real

section L2
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (T : Step X)

local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

theorem inner_vec (f g : C(X,ℂ)) :
    ⟪ℓ[T] f, ℓ[T] g⟫_ℂ = ∫ x, conj (f x) * g x ∂T.μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := T.μ) (𝕜 := ℂ) f,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := T.μ) (𝕜 := ℂ) g] with x hf hg
  rw [hf, hg, RCLike.inner_apply']

theorem inner_real (u v : C(X,ℝ)) :
    ⟪ℓ[T] (cplx u), ℓ[T] (cplx v)⟫_ℂ = ((∫ x, u x * v x ∂T.μ : ℝ) : ℂ) := by
  rw [inner_vec, ← integral_complex_ofReal]
  simp [cplx]

theorem norm_real_sq (u : C(X,ℝ)) : ‖ℓ[T] (cplx u)‖ ^ 2 = ∫ x, u x * u x ∂T.μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_real]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

theorem norm_vec (f : C(X,ℂ)) : ‖ℓ[T] f‖ ≤ ‖f‖ := by
  refine ((ℓ[T]).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine (ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (μ := T.μ) (𝕜 := ℂ)).trans ?_
  simp [measureUnivNNReal]

/-- The kernel with its first argument fixed, as a continuous function of that argument. -/
def kern : C(X, C(X,ℂ)) :=
  ContinuousMap.curry ⟨fun p : X × X => ((T.K p.1 p.2 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp T.cont⟩

omit [CompactSpace X] [BorelSpace X] in
theorem kern_apply (x y : X) : kern T x y = (T.K x y : ℂ) := rfl

omit [BorelSpace X] in
theorem norm_kern (x : X) : ‖kern T x‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun y => ?_
  rw [kern_apply, Complex.norm_of_nonneg (T.pos.le.trans (T.range x y).1)]
  exact (T.range x y).2

/-- Applying the kernel to a square-integrable function gives a continuous function. -/
def kfun (f : Lp ℂ 2 T.μ) : C(X,ℂ) :=
  ⟨fun x => ⟪ℓ[T] (kern T x), f⟫_ℂ,
    ((ℓ[T]).continuous.comp (kern T).continuous).inner continuous_const⟩

theorem norm_kfun (f : Lp ℂ 2 T.μ) : ‖kfun T f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  exact (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((norm_vec T _).trans (norm_kern T x)))

def klin : Lp ℂ 2 T.μ →ₗ[ℂ] C(X,ℂ) where
  toFun := kfun T
  map_add' f g := by
    ext x
    change ⟪ℓ[T] (kern T x), f + g⟫_ℂ = ⟪ℓ[T] (kern T x), f⟫_ℂ + ⟪ℓ[T] (kern T x), g⟫_ℂ
    exact inner_add_right _ _ _
  map_smul' c f := by
    ext x
    change ⟪ℓ[T] (kern T x), c • f⟫_ℂ = c * ⟪ℓ[T] (kern T x), f⟫_ℂ
    exact inner_smul_right _ _ _

/-- The transfer operator on square-integrable functions. -/
def op : Lp ℂ 2 T.μ →L[ℂ] Lp ℂ 2 T.μ :=
  (ℓ[T]).comp ((klin T).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_kfun T f)

theorem op_apply (f : Lp ℂ 2 T.μ) : op T f = ℓ[T] (kfun T f) := rfl

theorem kfun_vec (g : C(X,ℂ)) (x : X) :
    kfun T (ℓ[T] g) x = ∫ y, (T.K x y : ℂ) * g y ∂T.μ := by
  change ⟪ℓ[T] (kern T x), ℓ[T] g⟫_ℂ = _
  rw [inner_vec]
  simp [kern_apply]

/-- Expansion of a quadratic form in the real and imaginary parts of a vector. -/
theorem expand (S : Lp ℂ 2 T.μ →L[ℂ] Lp ℂ 2 T.μ) (f : C(X,ℂ)) :
    ⟪S (ℓ[T] f), ℓ[T] f⟫_ℂ =
      ⟪S (ℓ[T] (cplx (rePart f))), ℓ[T] (cplx (rePart f))⟫_ℂ +
      Complex.I * ⟪S (ℓ[T] (cplx (rePart f))), ℓ[T] (cplx (imPart f))⟫_ℂ -
      Complex.I * ⟪S (ℓ[T] (cplx (imPart f))), ℓ[T] (cplx (rePart f))⟫_ℂ +
      ⟪S (ℓ[T] (cplx (imPart f))), ℓ[T] (cplx (imPart f))⟫_ℂ := by
  have e : ℓ[T] f = ℓ[T] (cplx (rePart f)) + Complex.I • ℓ[T] (cplx (imPart f)) := by
    conv_lhs => rw [split f]
    rw [map_add, map_smul]
  rw [e]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I]
  linear_combination (-⟪S (ℓ[T] (cplx (imPart f))), ℓ[T] (cplx (imPart f))⟫_ℂ) * Complex.I_sq

theorem norm_vec_sq (f : C(X,ℂ)) :
    ‖ℓ[T] f‖ ^ 2 = ∫ x, rePart f x * rePart f x ∂T.μ + ∫ x, imPart f x * imPart f x ∂T.μ := by
  have e := expand T (ContinuousLinearMap.id ℂ _) f
  simp only [ContinuousLinearMap.id_apply, inner_real] at e
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), e]
  simp

section Regular
variable [T2Space X] [SecondCountableTopology X]

theorem kfun_real (u : C(X,ℝ)) : kfun T (ℓ[T] (cplx u)) = cplx (T.act u) := by
  ext x
  rw [kfun_vec]
  change _ = ((∫ y, T.K x y * u y ∂T.μ : ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  simp [cplx]

/-- On real continuous functions the operator is the transfer step of the slice. -/
theorem op_real (u : C(X,ℝ)) : op T (ℓ[T] (cplx u)) = ℓ[T] (cplx (T.act u)) := by
  rw [op_apply, kfun_real]

theorem act_symm (symm : ∀ x y, T.K x y = T.K y x) (u v : C(X,ℝ)) :
    ∫ x, T.act u x * v x ∂T.μ = ∫ x, T.act v x * u x ∂T.μ := by
  let F : X → X → ℝ := fun x y => T.K x y * v y * u x
  have hF : Integrable (Function.uncurry F) (T.μ.prod T.μ) := by
    have k : Continuous (fun p : X × X => T.K p.1 p.2) := T.cont
    have c : Continuous (Function.uncurry F) :=
      (k.mul (v.continuous.comp continuous_snd)).mul (u.continuous.comp continuous_fst)
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have l (x : X) : T.act u x * v x = ∫ y, F y x ∂T.μ := by
    change (∫ y, T.K x y * u y ∂T.μ) * v x = _
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, symm x y]
    ring
  have r (x : X) : T.act v x * u x = ∫ y, F x y ∂T.μ := by
    change (∫ y, T.K x y * v y ∂T.μ) * u x = _
    rw [← integral_mul_const]
  simp only [l, r]
  exact (integral_integral_swap hF).symm

theorem form_vec (symm : ∀ x y, T.K x y = T.K y x) (f : C(X,ℂ)) :
    ⟪op T (ℓ[T] f), ℓ[T] f⟫_ℂ =
      ((∫ x, T.act (rePart f) x * rePart f x ∂T.μ +
        ∫ x, T.act (imPart f) x * imPart f x ∂T.μ : ℝ) : ℂ) := by
  have hs := act_symm T symm (imPart f) (rePart f)
  rw [expand, op_real, op_real, inner_real, inner_real, inner_real, inner_real, hs,
    Complex.ofReal_add]
  ring

theorem dense : DenseRange (ℓ[T]) :=
  ContinuousMap.toLp_denseRange (E := ℂ) (μ := T.μ) (𝕜 := ℂ) (p := 2) (by simp)

/-- Reflection positivity on real continuous functions gives a positive operator on L². -/
theorem op_pos (symm : ∀ x y, T.K x y = T.K y x)
    (rp : ∀ u : C(X,ℝ), 0 ≤ ∫ x, u x * T.act u x ∂T.μ) : (op T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  refine (dense T).induction_on f ?_ fun g => ?_
  · have a : Continuous (fun v => ⟪op T v, v⟫_ℂ) := (op T).continuous.inner continuous_id
    have b : Continuous (fun v => RCLike.re ⟪op T v, v⟫_ℂ) := RCLike.continuous_re.comp a
    exact (isClosed_eq (Complex.continuous_ofReal.comp b) a).inter
      (isClosed_le continuous_const b)
  · rw [form_vec T symm g]
    have q (u : C(X,ℝ)) : 0 ≤ ∫ x, T.act u x * u x ∂T.μ := by
      simpa only [mul_comm] using rp u
    refine ⟨by simp, ?_⟩
    simpa using add_nonneg (q (rePart g)) (q (imPart g))

/-- The quadratic form is at most the eigenvalue of a positive eigenfunction. -/
theorem form_le (symm : ∀ x y, T.K x y = T.K y x) {r : ℝ} {h : C(X,ℝ)}
    (hh : ∀ x, 0 < h x) (he : ∀ x, T.act h x = r * h x) (u : C(X,ℝ)) :
    ∫ x, T.act u x * u x ∂T.μ ≤ r * ∫ x, u x * u x ∂T.μ := by
  let F : X → X → ℝ := fun x y => T.K x y * ((u x)^2 / h x * h y - u x * u y)
  have c : Continuous F.uncurry := by
    have w : ∀ p : X × X, h p.1 ≠ 0 := fun p => (hh p.1).ne'
    have z : Continuous (fun p : X × X => T.K p.1 p.2) := T.cont
    unfold Function.uncurry
    fun_prop (disch := exact w _)
  have a : 0 ≤ ∫ x, ∫ y, F x y ∂T.μ ∂T.μ := by
    refine symmetrize T.μ F c (fun x y => ?_)
    have hx := (hh x).ne'
    have hy := (hh y).ne'
    have k : 0 ≤ T.K x y := T.pos.le.trans (T.range x y).1
    have q : (u x)^2 / h x * h y - u x * u y + ((u y)^2 / h y * h x - u y * u x) =
        (u x * h y - u y * h x)^2 / (h x * h y) := by
      field_simp
      ring
    have e : F x y + F y x = T.K x y * ((u x * h y - u y * h x)^2 / (h x * h y)) := by
      simp only [F]
      rw [symm y x, ← q]
      ring
    rw [e]
    exact mul_nonneg k (div_nonneg (sq_nonneg _) (mul_pos (hh x) (hh y)).le)
  have i (x : X) : ∫ y, F x y ∂T.μ = r * (u x * u x) - T.act u x * u x := by
    have hx := (hh x).ne'
    have A := (T.integrable x h).const_mul ((u x)^2 / h x)
    have B := (T.integrable x u).const_mul (u x)
    have e (y : X) : F x y = (u x)^2 / h x * (T.K x y * h y) - u x * (T.K x y * u y) := by
      simp only [F]
      ring
    simp only [e]
    rw [integral_sub A B, integral_const_mul, integral_const_mul]
    change (u x)^2 / h x * T.act h x - u x * T.act u x = _
    rw [he x, mul_comm r (h x), ← mul_assoc, div_mul_cancel₀ _ hx]
    ring
  simp only [i] at a
  have j : Integrable (fun x => r * (u x * u x)) T.μ :=
    ((u.continuous.mul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul r
  have k : Integrable (fun x => T.act u x * u x) T.μ :=
    ((T.act u).continuous.mul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub j k, integral_const_mul] at a
  linarith

theorem form_le_vec (symm : ∀ x y, T.K x y = T.K y x) {r : ℝ} {h : C(X,ℝ)}
    (hh : ∀ x, 0 < h x) (he : ∀ x, T.act h x = r * h x) (f : C(X,ℂ)) :
    RCLike.re ⟪op T (ℓ[T] f), ℓ[T] f⟫_ℂ ≤ r * ‖ℓ[T] f‖ ^ 2 := by
  rw [form_vec T symm f, norm_vec_sq, RCLike.re_to_complex, Complex.ofReal_re, mul_add]
  exact add_le_add (form_le T symm hh he _) (form_le T symm hh he _)

/-- A positive eigenfunction bounds the norm of the operator by its eigenvalue. -/
theorem op_norm (symm : ∀ x y, T.K x y = T.K y x)
    (rp : ∀ u : C(X,ℝ), 0 ≤ ∫ x, u x * T.act u x ∂T.μ) {r : ℝ} (hr : 0 < r) {h : C(X,ℝ)}
    (hh : ∀ x, 0 < h x) (he : ∀ x, T.act h x = r * h x) : ‖op T‖ ≤ r := by
  have bound : ∀ v : Lp ℂ 2 T.μ, RCLike.re ⟪op T v, v⟫_ℂ ≤ r * ‖v‖ ^ 2 := by
    intro v
    refine (dense T).induction_on v ?_ fun g => form_le_vec T symm hh he g
    exact isClosed_le (RCLike.continuous_re.comp ((op T).continuous.inner continuous_id))
      (continuous_const.mul (continuous_norm.pow 2))
  have pos := op_pos T symm rp
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (T := op T) pos.isSymmetric]
  refine ciSup_le fun v => ?_
  have n0 : 0 ≤ (op T).reApplyInnerSelf v := pos.2 v
  show |(op T).reApplyInnerSelf v / ‖v‖ ^ 2| ≤ r
  rcases (sq_nonneg ‖v‖).eq_or_lt with z|z
  · rw [← z, div_zero, abs_zero]
    exact hr.le
  · rw [abs_div, abs_of_nonneg n0, abs_of_pos z, div_le_iff₀ z]
    exact bound v

end Regular

local notation "ℓ∞[" T "]" => ContinuousMap.toLp (E := ℂ) ∞ (WilsonTransfer.Step.μ T) ℂ

/-- Multiplication of a square-integrable function by an essentially bounded one. -/
abbrev bmul (F : Lp ℂ ∞ T.μ) (g : Lp ℂ 2 T.μ) : Lp ℂ 2 T.μ :=
  @HSMul.hSMul (Lp ℂ ∞ T.μ) (Lp ℂ 2 T.μ) (Lp ℂ 2 T.μ) _ F g

/-- Multiplication by a continuous real function. -/
def mult (a : C(X,ℝ)) : Lp ℂ 2 T.μ →L[ℂ] Lp ℂ 2 T.μ :=
  LinearMap.mkContinuous
    { toFun := fun g => bmul T (ℓ∞[T] (cplx a)) g
      map_add' := fun f g => Lp.add_smul (r := 2) _ f g
      map_smul' := fun c g => (Lp.smul_comm (r := 2) c _ g).symm }
    ‖ℓ∞[T] (cplx a)‖ (fun g => Lp.norm_smul_le (r := 2) _ g)

theorem mult_coe (a : C(X,ℝ)) (f : Lp ℂ 2 T.μ) :
    mult T a f =ᵐ[T.μ] fun x => (a x : ℂ) * f x := by
  have h1 := Lp.coeFn_lpSMul (r := 2) (ℓ∞[T] (cplx a)) f
  have h2 := ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (μ := T.μ) (𝕜 := ℂ) (cplx a)
  filter_upwards [h1, h2] with x e1 e2
  exact e1.trans (by rw [Pi.smul_apply', e2, smul_eq_mul]; rfl)

theorem mult_vec (a : C(X,ℝ)) (g : C(X,ℂ)) : mult T a (ℓ[T] g) = ℓ[T] (cplx a * g) := by
  apply Lp.ext
  filter_upwards [mult_coe T a (ℓ[T] g),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := T.μ) (𝕜 := ℂ) g,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := T.μ) (𝕜 := ℂ) (cplx a * g)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem inner_mult (a : C(X,ℝ)) (f g : Lp ℂ 2 T.μ) :
    ⟪mult T a f, g⟫_ℂ = ∫ x, (a x : ℂ) * (conj (f x) * g x) ∂T.μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mult_coe T a f] with x h1
  rw [h1, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem mult_pos (a : C(X,ℝ)) (ha : ∀ x, 0 ≤ a x) : (mult T a).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  rw [inner_mult]
  have e : ∫ x, (a x : ℂ) * (conj (f x) * f x) ∂T.μ = ((∫ x, a x * ‖f x‖ ^ 2 ∂T.μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul']
    push_cast
    ring
  rw [e]
  refine ⟨by simp, ?_⟩
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (ha x) (sq_nonneg _)

theorem norm_mult (a : C(X,ℝ)) : ‖mult T a‖ ≤ ‖a‖ := by
  refine (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans ?_
  refine ((ℓ∞[T]).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_cplx a)
  refine (ContinuousMap.toLp_norm_le (E := ℂ) (p := ∞) (μ := T.μ) (𝕜 := ℂ)).trans ?_
  simp [measureUnivNNReal]

theorem mult_sub (a b : C(X,ℝ)) : mult T a - mult T b = mult T (a - b) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  change ⇑(mult T a f - mult T b f) =ᵐ[T.μ] ⇑(mult T (a - b) f)
  filter_upwards [Lp.coeFn_sub (mult T a f) (mult T b f), mult_coe T a f, mult_coe T b f,
    mult_coe T (a - b) f] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, ContinuousMap.sub_apply]
  push_cast
  ring

/-- A continuous family of functions gives a norm-continuous family of probes. -/
theorem mult_cont {P : Type} [TopologicalSpace P] {a : P → C(X,ℝ)} (hc : Continuous a) :
    Continuous (fun i => mult T (a i)) := by
  have l : LipschitzWith 1 (mult T) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, mult_sub, NNReal.coe_one, one_mul]
    exact norm_mult T (a - b)
  exact l.continuous.comp hc

end L2
end Kernel
end
end Theory.EuclideanWord
