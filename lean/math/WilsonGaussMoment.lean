import math.WilsonPolarSize
import math.WilsonGaussLaw

/-!
# The moments of a Gaussian matrix with a constant which does not depend on the size

Let X be a complex N×N matrix with the density proportional to exp(-c‖X‖²), where ‖X‖ is the Frobenius norm.
Then E tr (X*X)^k ≤ k! (N/c)^k for the normalised trace tr (`gauss_moment`). The proof is Gaussian integration
by parts, which gives the recursion

  E Tr (X*X)^(k+1) = (1/c) ∑_{i+j=k} E Tr (X*X)^i Tr (X*X)^j ≤ (k+1) (N/c) E Tr (X*X)^k.

So the unitary noise g with the law `kick N c` satisfies ‖g-1‖_p ≤ 3√(p·2N/c) for all p (`kick_fine`).
-/

set_option autoImplicit false

namespace Theory.WilsonGaussMoment
open MeasureTheory Theory.TraceMatrix Theory.WilsonCayley Theory.WilsonPolar Theory.WilsonGaussLaw
open Theory.WilsonPolarSize Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexOrder
noncomputable section

/-! ## Integration by parts for the Gaussian law -/

section
variable {V E : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]

/-- A continuous function which grows at most like a power of the norm. -/
def Tame (f : V → E) : Prop := Continuous f ∧ ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)^m

namespace Tame

theorem const (a : E) : Tame fun _ : V => a := ⟨continuous_const,‖a‖,0,norm_nonneg a,fun x => by simp⟩

theorem ident : Tame fun x : V => x := ⟨continuous_id,1,1,zero_le_one,fun x => by simp⟩

theorem of_le {F : Type} [NormedAddCommGroup F] {f : V → E} {g : V → F} (h : Tame f) (c : Continuous g)
    {K : ℝ} (K0 : 0 ≤ K) (k : ∀ x, ‖g x‖ ≤ K * ‖f x‖) : Tame g := by
  obtain ⟨_,C,m,C0,b⟩ := h
  refine ⟨c,K * C,m,mul_nonneg K0 C0,fun x => (k x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b x) K0

theorem add {f g : V → E} (h : Tame f) (k : Tame g) : Tame fun x => f x + g x := by
  obtain ⟨c,C,m,C0,b⟩ := h
  obtain ⟨d,D,n,D0,e⟩ := k
  refine ⟨c.add d,C + D,m + n,add_nonneg C0 D0,fun x => (norm_add_le _ _).trans ?_⟩
  have one : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  rw [add_mul]
  exact add_le_add
    ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (Nat.le_add_right m n)) C0))
    ((e x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (Nat.le_add_left n m)) D0))

theorem sum {ι : Type} {s : Finset ι} {f : ι → V → E} (h : ∀ i ∈ s, Tame (f i)) :
    Tame fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (V := V) (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul {R : Type} [NormedRing R] {f g : V → R} (h : Tame f) (k : Tame g) :
    Tame fun x => f x * g x := by
  obtain ⟨c,C,m,C0,b⟩ := h
  obtain ⟨d,D,n,D0,e⟩ := k
  refine ⟨c.mul d,C * D,m + n,mul_nonneg C0 D0,fun x => (norm_mul_le _ _).trans ?_⟩
  refine (mul_le_mul (b x) (e x) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

theorem pow {R : Type} [NormedRing R] {f : V → R} (h : Tame f) (k : ℕ) : Tame fun x => f x^k := by
  induction k with
  | zero => simpa using const (V := V) (1 : R)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Such functions are integrable for the Gaussian law. -/
theorem integrable {f : V → E} (h : Tame f) {c : ℝ} (hc : 0 < c) : Integrable f (gauss V c) := by
  obtain ⟨cf,C,m,C0,b⟩ := h
  have := gauss_prob (V := V) hc
  have i := ((WilsonSize.Small.iff_integral (by omega)).mp
    (gauss_small (V := V) hc (k := m+1) (by omega))).2.2.1
  refine (((integrable_const 1).add i).const_mul (C * 2^(2*(m+1)-1))).mono' cf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (b x).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have one : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  refine (pow_le_pow_right₀ one (by omega : m ≤ 2*(m+1))).trans ?_
  simpa using add_pow_le zero_le_one (norm_nonneg x) (2*(m+1))

end Tame

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gauss_integral (c : ℝ) (f : V → ℝ) :
    ∫ x, f x ∂gauss V c = ∫ x, f x * Real.exp (-c * ‖x‖^2) ∂flat V c := by
  rw [gauss,integral_withDensity_eq_integral_toReal_smul (WilsonThird.bell_meas c)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [WilsonThird.bell,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_comm]

theorem gauss_integrable {c : ℝ} {f : V → ℝ} (h : Integrable f (gauss V c)) :
    Integrable (fun x => f x * Real.exp (-c * ‖x‖^2)) (flat V c) := by
  rw [gauss,integrable_withDensity_iff_integrable_smul' (WilsonThird.bell_meas c)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [WilsonThird.bell,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_comm]

/-- **Gaussian integration by parts** in the direction v. -/
theorem parts {c : ℝ} (hc : 0 < c) {f f' : V → ℝ} (hf : Tame f) (hf' : Tame f') (v : V)
    (d : ∀ x, HasDerivAt (fun t : ℝ => f (x + t • v)) (f' x) 0) :
    ∫ x, f' x ∂gauss V c = 2 * c * ∫ x, f x * ⟪v,x⟫_ℝ ∂gauss V c := by
  have := flat_haar (V := V) hc
  have tv : Tame fun x : V => ⟪v,x⟫_ℝ :=
    Tame.ident.of_le (by fun_prop) (norm_nonneg v) fun x => norm_inner_le_norm v x
  have g (x : V) : HasDerivAt (fun t : ℝ => Real.exp (-c * ‖x + t • v‖^2))
      (-(2 * c) * ⟪v,x⟫_ℝ * Real.exp (-c * ‖x‖^2)) 0 := by
    have e (t : ℝ) : ‖x + t • v‖^2 = ‖x‖^2 + 2 * (t * ⟪v,x⟫_ℝ) + t^2 * ‖v‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
        real_inner_comm]
    simp only [e]
    have a := (((((hasDerivAt_id (0:ℝ)).mul_const ⟪v,x⟫_ℝ).const_mul 2).const_add (‖x‖^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖^2))).const_mul (-c)
    refine a.exp.congr_deriv ?_
    simp
    ring
  have i := gauss_integrable (hf.integrable hc)
  have i' := gauss_integrable (hf'.integrable hc)
  have j := (gauss_integrable ((hf.mul tv).integrable hc)).const_mul (-(2 * c))
  have p := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := flat V c)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := fun x => Real.exp (-c * ‖x‖^2))
    (g' := fun x => -(2 * c) * ⟪v,x⟫_ℝ * Real.exp (-c * ‖x‖^2)) (v := v) i' (j.congr
      (Filter.Eventually.of_forall fun x => by
        simp only [ContinuousLinearMap.mul_apply']
        ring)) i (fun x _ => d x) fun x _ => g x
  simp only [ContinuousLinearMap.mul_apply'] at p
  rw [gauss_integral,gauss_integral,← neg_eq_iff_eq_neg.mpr p,← integral_const_mul,← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  ring

end

/-! ## The trace of a real linear map on matrices -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The trace of a real linear map L on the matrices, in the basis of the matrix units and their multiples
with the factor i. -/
def flow (L : Matrix N N ℂ → Matrix N N ℂ) : ℝ :=
  ∑ i, ∑ j, ((L (Matrix.single i j 1) i j).re + (L (Matrix.single i j Complex.I) i j).im)

theorem flow_add (L K : Matrix N N ℂ → Matrix N N ℂ) : flow (fun v => L v + K v) = flow L + flow K := by
  unfold flow
  simp only [← Finset.sum_add_distrib,Matrix.add_apply,Complex.add_re,Complex.add_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem flow_zero : flow (fun _ : Matrix N N ℂ => (0 : Matrix N N ℂ)) = 0 := by simp [flow]

theorem flow_sum {ι : Type} (s : Finset ι) (L : ι → Matrix N N ℂ → Matrix N N ℂ) :
    flow (fun v => ∑ l ∈ s, L l v) = ∑ l ∈ s, flow (L l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flow_zero (N := N)
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    rw [flow_add,ih]

theorem sand_apply (B C : Matrix N N ℂ) (a b i j : N) (z : ℂ) :
    (B * Matrix.single a b z * C) i j = B i a * z * C b j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same]
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx,zero_mul]
  · simp

theorem flow_sand (B C : Matrix N N ℂ) : flow (fun v => B * v * C) = 2 * (B.trace * C.trace).re := by
  unfold flow
  simp only [sand_apply]
  rw [Matrix.trace,Matrix.trace,Finset.sum_mul_sum,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

theorem flow_star (B C : Matrix N N ℂ) : flow (fun v => B * vᴴ * C) = 0 := by
  unfold flow
  simp only [Matrix.conjTranspose_single,sand_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp

theorem inner_flow (X Y : Matrix N N ℂ) : ⟪X,Y⟫_ℝ = ∑ i, ∑ j,
    (⟪Matrix.single i j (1:ℂ),X⟫_ℝ * ⟪Matrix.single i j (1:ℂ),Y⟫_ℝ +
      ⟪Matrix.single i j Complex.I,X⟫_ℝ * ⟪Matrix.single i j Complex.I,Y⟫_ℝ) := by
  have e (i j : N) (z : ℂ) (M : Matrix N N ℂ) : ⟪Matrix.single i j z,M⟫_ℝ = (star z * M i j).re := by
    rw [inner_def,Matrix.conjTranspose_single,Matrix.trace_single_mul]
    rfl
  simp only [e]
  rw [inner_def,Matrix.trace,Complex.re_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem flow_inner (L : Matrix N N ℂ → Matrix N N ℂ) : flow L = ∑ i, ∑ j,
    (⟪Matrix.single i j (1:ℂ),L (Matrix.single i j 1)⟫_ℝ +
      ⟪Matrix.single i j Complex.I,L (Matrix.single i j Complex.I)⟫_ℝ) := by
  have e (i j : N) (z : ℂ) (M : Matrix N N ℂ) : ⟪Matrix.single i j z,M⟫_ℝ = (star z * M i j).re := by
    rw [inner_def,Matrix.conjTranspose_single,Matrix.trace_single_mul]
    rfl
  simp only [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

/-! ## The power X (X*X)^k -/

section
variable {R : Type} [Ring R]

/-- The derivative of x (y x)^k in the direction (v,w). -/
def rise (k : ℕ) (x y v w : R) : R :=
  v * (y * x)^k + ∑ l ∈ Finset.range k, x * (y * x)^l * (w * x + y * v) * (y * x)^(k-1-l)

theorem rise_succ (k : ℕ) (x y v w : R) :
    rise (k+1) x y v w = rise k x y v w * (y * x) + x * (y * x)^k * (w * x + y * v) := by
  unfold rise
  rw [add_mul,Finset.sum_mul,Finset.sum_range_succ,pow_succ,mul_assoc v]
  have e : k + 1 - 1 - k = 0 := by omega
  rw [e,pow_zero,mul_one,add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  have f : k + 1 - 1 - l = (k - 1 - l) + 1 := by
    have := Finset.mem_range.mp hl
    omega
  rw [f,pow_succ,mul_assoc (_ * _) (_ ^ _)]

end

theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)

theorem rise_deriv {R : Type} [NormedRing R] [NormedAlgebra ℝ R] (k : ℕ) (x y v w : R) :
    HasDerivAt (fun t : ℝ => (x + t • v) * ((y + t • w) * (x + t • v))^k) (rise k x y v w) 0 := by
  have a := line_deriv x v
  have b := line_deriv y w
  induction k with
  | zero => simpa [rise] using a
  | succ k ih =>
    have d := (ih.mul (b.mul a)).congr_deriv (g' := rise (k+1) x y v w) (by
      simp only [Pi.mul_apply,zero_smul,add_zero]
      exact (rise_succ k x y v w).symm)
    refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]
    rw [pow_succ,mul_assoc]

/-- The derivative of X (X*X)^k in the direction v. -/
def slope (k : ℕ) (X v : Matrix N N ℂ) : Matrix N N ℂ := rise k X Xᴴ v vᴴ

theorem slope_deriv (k : ℕ) (X v : Matrix N N ℂ) :
    HasDerivAt (fun t : ℝ => (X + t • v) * ((X + t • v)ᴴ * (X + t • v))^k) (slope k X v) 0 := by
  have e (t : ℝ) : (X + t • v)ᴴ = Xᴴ + t • vᴴ := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial]
  simp only [e]
  exact rise_deriv k X Xᴴ v vᴴ

/-- The powers of a positive matrix have real traces, and the moments of the eigenvalues satisfy
Chebyshev's inequality. -/
theorem trace_mul_le {A : Matrix N N ℂ} (h : A.PosSemidef) (i j : ℕ) :
    ((A^i).trace * (A^j).trace).re ≤ Fintype.card N * (A^(i+j)).trace.re := by
  have e (k : ℕ) : (A^k).trace = ((∑ x, h.1.eigenvalues x^k : ℝ) : ℂ) := by
    conv_lhs => rw [h.1.spectral_theorem]
    rw [← map_pow,Matrix.diagonal_pow,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
    simp
  rw [e,e,e,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  have m : Monovary (fun x => h.1.eigenvalues x^i) fun x => h.1.eigenvalues x^j := fun x y l =>
    pow_le_pow_left₀ (h.eigenvalues_nonneg x)
      (lt_of_pow_lt_pow_left₀ j (h.eigenvalues_nonneg y) l).le i
  refine m.sum_mul_sum_le_card_mul_sum.trans_eq ?_
  simp only [pow_add]

/-- The trace of the derivative. -/
theorem flow_slope (k : ℕ) (X : Matrix N N ℂ) :
    flow (slope k X) ≤ 2 * (k+1) * Fintype.card N * ((Xᴴ * X)^k).trace.re := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  have z : flow (fun v => v * (Xᴴ * X)^k) = 2 * Fintype.card N * ((Xᴴ * X)^k).trace.re := by
    have e := flow_sand 1 ((Xᴴ * X)^k)
    simp only [Matrix.one_mul,Matrix.trace_one] at e
    rw [e,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
    ring
  have t (l : ℕ) (hl : l ∈ Finset.range k) :
      flow (fun v => X * (Xᴴ * X)^l * (vᴴ * X + Xᴴ * v) * (Xᴴ * X)^(k-1-l)) ≤
        2 * Fintype.card N * ((Xᴴ * X)^k).trace.re := by
    have e : (fun v => X * (Xᴴ * X)^l * (vᴴ * X + Xᴴ * v) * (Xᴴ * X)^(k-1-l)) = fun v =>
        X * (Xᴴ * X)^l * vᴴ * (X * (Xᴴ * X)^(k-1-l)) + X * (Xᴴ * X)^l * Xᴴ * v * (Xᴴ * X)^(k-1-l) := by
      funext v
      simp only [mul_add,add_mul,Matrix.mul_assoc]
    have f : (X * (Xᴴ * X)^l * Xᴴ).trace = ((Xᴴ * X)^(l+1)).trace := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,← pow_succ]
    have g : l + 1 + (k - 1 - l) = k := by
      have := Finset.mem_range.mp hl
      omega
    have b := trace_mul_le h (l+1) (k-1-l)
    rw [g] at b
    rw [e,flow_add,flow_star,flow_sand,f,zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  unfold slope rise
  rw [flow_add,flow_sum,z]
  refine (add_le_add le_rfl (Finset.sum_le_sum t)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-! ## The moments -/

omit [DecidableEq N] in
theorem tame_star {f : Matrix N N ℂ → Matrix N N ℂ} (h : Tame f) : Tame fun X => (f X)ᴴ :=
  h.of_le h.1.matrix_conjTranspose zero_le_one fun X => by
    rw [one_mul,Matrix.frobenius_norm_conjTranspose]

theorem tame_inner {f : Matrix N N ℂ → Matrix N N ℂ} (h : Tame f) (v : Matrix N N ℂ) :
    Tame fun X => ⟪v,f X⟫_ℝ :=
  h.of_le (continuous_const.inner h.1) (norm_nonneg v) fun X => norm_inner_le_norm v (f X)

theorem tame_square : Tame fun X : Matrix N N ℂ => Xᴴ * X := (tame_star Tame.ident).mul Tame.ident

theorem tame_slope (k : ℕ) (v : Matrix N N ℂ) : Tame fun X => slope k X v :=
  ((Tame.const v).mul (tame_square.pow k)).add (Tame.sum fun l _ =>
    ((Tame.ident.mul (tame_square.pow l)).mul (((Tame.const vᴴ).mul Tame.ident).add
      ((tame_star Tame.ident).mul (Tame.const v)))).mul (tame_square.pow _))

theorem tame_trace (k : ℕ) : Tame fun X : Matrix N N ℂ => ((Xᴴ * X)^k).trace.re := by
  have h := tame_inner (tame_square.pow k) (1 : Matrix N N ℂ)
  simpa only [inner_def,Matrix.conjTranspose_one,Matrix.one_mul] using h

/-- The recursion for the moments. -/
theorem moment_step {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ X : Matrix N N ℂ, ((Xᴴ * X)^(k+1)).trace.re ∂gauss (Matrix N N ℂ) c ≤
      (k+1) * (Fintype.card N / c) * ∫ X : Matrix N N ℂ, ((Xᴴ * X)^k).trace.re ∂gauss (Matrix N N ℂ) c := by
  let F (X : Matrix N N ℂ) : Matrix N N ℂ := X * (Xᴴ * X)^k
  have tF : Tame F := Tame.ident.mul (tame_square.pow k)
  let γ := gauss (Matrix N N ℂ) c
  have one (v : Matrix N N ℂ) : ∫ X, ⟪v,slope k X v⟫_ℝ ∂γ = 2 * c * ∫ X, ⟪v,F X⟫_ℝ * ⟪v,X⟫_ℝ ∂γ :=
    parts hc (tame_inner tF v) (tame_inner (tame_slope k v) v) v fun X =>
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) (slope_deriv k X v)
  have i1 (v : Matrix N N ℂ) : Integrable (fun X => ⟪v,slope k X v⟫_ℝ) γ :=
    (tame_inner (tame_slope k v) v).integrable hc
  have i2 (v : Matrix N N ℂ) : Integrable (fun X => ⟪v,F X⟫_ℝ * ⟪v,X⟫_ℝ) γ :=
    ((tame_inner tF v).mul (tame_inner Tame.ident v)).integrable hc
  have j1 (i j : N) : Integrable (fun X => ⟪Matrix.single i j (1:ℂ),slope k X (Matrix.single i j 1)⟫_ℝ +
      ⟪Matrix.single i j Complex.I,slope k X (Matrix.single i j Complex.I)⟫_ℝ) γ := (i1 _).add (i1 _)
  have j2 (i j : N) : Integrable (fun X => ⟪Matrix.single i j (1:ℂ),F X⟫_ℝ * ⟪Matrix.single i j (1:ℂ),X⟫_ℝ +
      ⟪Matrix.single i j Complex.I,F X⟫_ℝ * ⟪Matrix.single i j Complex.I,X⟫_ℝ) γ := (i2 _).add (i2 _)
  have a : ∫ X, flow (slope k X) ∂γ = 2 * c * ∫ X, ⟪F X,X⟫_ℝ ∂γ := by
    simp only [flow_inner,inner_flow (F _)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j1 i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j2 i j,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => j1 i j,integral_finsetSum _ fun j _ => j2 i j,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (i1 _) (i1 _),integral_add (i2 _) (i2 _),one,one,mul_add]
  have b (X : Matrix N N ℂ) : ⟪F X,X⟫_ℝ = ((Xᴴ * X)^(k+1)).trace.re := by
    rw [real_inner_comm,inner_def,← Matrix.mul_assoc,← pow_succ']
  simp only [b] at a
  have i3 : Integrable (fun X => flow (slope k X)) γ := by
    simp only [flow_inner]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j1 i j
  have d := integral_mono i3 (((tame_trace k).integrable hc).const_mul (2 * (k+1) * Fintype.card N))
    (flow_slope k)
  rw [a,integral_const_mul] at d
  refine le_of_mul_le_mul_left (d.trans_eq ?_) (by positivity : 0 < 2 * c)
  field_simp
  rfl

variable [Nonempty N]

/-- **The moments of a Gaussian matrix.** The bound is k! (N/c)^k for the normalised trace of (X*X)^k. -/
theorem gauss_moment {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun X : Matrix N N ℂ => ((Xᴴ * X)^k).trace.re) (gauss (Matrix N N ℂ) c) ∧
      ∫ X : Matrix N N ℂ, ((Xᴴ * X)^k).trace.re / Fintype.card N ∂gauss (Matrix N N ℂ) c ≤
        k.factorial * (Fintype.card N / c)^k := by
  refine ⟨(tame_trace k).integrable hc,?_⟩
  have := gauss_prob (V := Matrix N N ℂ) hc
  have c0 : (0:ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  rw [integral_div]
  induction k with
  | zero => simp [c0.ne']
  | succ k ih =>
    refine (div_le_div_of_nonneg_right (moment_step hc k) c0.le).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

/-- **The size of the unitary noise.** The exponent is p = 2^(n+1), and the bound 3√(p·2N/c) for the distance
of the noise from 1 in L^p does not depend on the size N if c is a multiple of N. -/
theorem kick_fine {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Fine (kick N c) n (fun g : Uni N => (g : Matrix N N ℂ) - 1)
      (3 * √(2^(n+1) * (2 * Fintype.card N / c))) := by
  have := kick_prob (N := N) hc
  have cont : Continuous fun g : Uni N => (g : Matrix N N ℂ) - 1 :=
    continuous_subtype_val.sub continuous_const
  have B0 : 0 ≤ 3 * √(2^(n+1) * (2 * Fintype.card N / c)) := by positivity
  refine ⟨B0,cont,TraceNorm.Trace.norm_le_of_pow (n := n) B0 ?_⟩
  have cl : Continuous fun g : Uni N => level n ((g : Matrix N N ℂ) - 1) ^ 2^(n+1) :=
    (level_cont n cont).pow _
  obtain ⟨i,m⟩ := gauss_moment (N := N) hc (2^n)
  rw [size_pow n cont,kick,integral_map (shift_meas 1).aemeasurable cl.aestronglyMeasurable]
  have pt (X : Matrix N N ℂ) : level n ((near (1 + (2:ℝ) • X) : Matrix N N ℂ) - 1) ^ 2^(n+1) ≤
      6^2^(n+1) * (((Xᴴ * X)^2^n).trace.re / Fintype.card N) := by
    rw [← level_trace,← mul_pow]
    refine pow_le_pow_left₀ (level_nonneg n _) ((near_level n _).trans ?_) _
    have s : level n ((2:ℝ) • X) ≤ 2 * level n X := by
      have a := fine_level.mp ((fine_level.mpr (le_refl (level n X))).smul 2)
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
    rw [add_sub_cancel_left]
    linarith only [s]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => pow_nonneg (level_nonneg n _) _)
    ((i.div_const _).const_mul _) (Filter.Eventually.of_forall pt)).trans ?_
  rw [integral_const_mul]
  have f : ((2^n).factorial : ℝ) ≤ ((2:ℝ)^n)^2^n := by exact_mod_cast Nat.factorial_le_pow (2^n)
  have p0 : 0 ≤ 2^(n+1) * (2 * Fintype.card N / c) := by positivity
  calc _ ≤ (6:ℝ)^2^(n+1) * (((2:ℝ)^n)^2^n * (Fintype.card N / c)^2^n) := by
        refine mul_le_mul_of_nonneg_left (m.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right f (by positivity)
    _ = _ := by
        rw [mul_pow,pow_succ' 2 n,pow_mul (√_),Real.sq_sqrt p0,pow_mul (6:ℝ),pow_mul (3:ℝ),← mul_pow,
          ← mul_pow,← mul_pow]
        congr 1
        rw [pow_succ]
        ring

end

end
end Theory.WilsonGaussMoment
