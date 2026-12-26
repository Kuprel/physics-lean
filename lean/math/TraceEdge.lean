import math.TraceState

/-!
# The transfer operator with an odd perturbation

Let u be unitary and let h be self-adjoint, such that the reflection of the first step maps u to its inverse
and h to -u*hu. Multiply the translates of exp(zh), carried back with u. On the line Re z = 1 the L² norm of
the product of T factors is at most exp((1 + 17κ²T)/2), if the operator norm of h is at most κ ≤ 1/2. So the
exponent is quadratic in h. The proof uses the positive semidefinite form ⟨F,H⟩ = τ(θ(F)*H) on the
functions on one side of the mirror: the first order in h is antisymmetric for this form.
-/

set_option autoImplicit false

namespace Theory.TraceEdge
open Complex NormedSpace Theory.TraceNorm Theory.TraceState
noncomputable section

/-! ## Symmetric and antisymmetric operators for a semidefinite form -/

/-- A log-convex sequence with exponential growth of rate R starts with a factor of at most R. -/
theorem first_step {a : ℕ → ℝ} {R C : ℝ} (a0 : ∀ n, 0 ≤ a n) (hR : 0 ≤ R)
    (hc : ∀ n, a (n+1) ^ 2 ≤ a n * a (n+2)) (hb : ∀ n, a n ≤ C * R^n) : a 1 ≤ R * a 0 := by
  by_contra h
  push Not at h
  have a1 : 0 < a 1 := (mul_nonneg hR (a0 0)).trans_lt h
  have p0 : 0 < a 0 := by
    refine (a0 0).lt_of_ne fun e => ?_
    have k := hc 0
    rw [← e,zero_mul] at k
    nlinarith only [k,a1]
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = a 1 / a 0 := ⟨_,rfl⟩
  have e1 : a 1 = ρ * a 0 := by rw [hρ,div_mul_cancel₀ _ p0.ne']
  have lt : R < ρ := by
    rw [e1] at h
    exact lt_of_mul_lt_mul_right h p0.le
  have ρ0 : 0 < ρ := hR.trans_lt lt
  -- the ratios of consecutive terms increase
  have grow (n : ℕ) : 0 < a n ∧ ρ * a n ≤ a (n+1) := by
    induction n with
    | zero => exact ⟨p0,e1.ge⟩
    | succ n ih =>
      obtain ⟨p,q⟩ := ih
      have p' : 0 < a (n+1) := (mul_pos ρ0 p).trans_le q
      refine ⟨p',le_of_mul_le_mul_left ?_ p⟩
      nlinarith only [hc n,mul_le_mul_of_nonneg_right q p'.le]
  have low (n : ℕ) : ρ^n * a 0 ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ρ0.le).trans (grow n).2
  have up (n : ℕ) : a 0 ≤ C * (R/ρ)^n := by
    have q := (low n).trans (hb n)
    rw [div_pow,mul_div_assoc',le_div_iff₀ (pow_pos ρ0 n)]
    linarith only [q]
  have lim : Filter.Tendsto (fun n : ℕ => C * (R/ρ)^n) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR ρ0.le) ((div_lt_one ρ0).mpr lt)).const_mul C
  have z := ge_of_tendsto' lim up
  linarith only [z,p0]

section Form
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The triangle inequality for the seminorm of the form. -/
theorem form_add (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x) {x y : V} {p q Q : ℝ}
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (Q0 : 0 ≤ Q) (hx : b x x ≤ p^2 * Q) (hy : b y y ≤ q^2 * Q) :
    b (x+y) (x+y) ≤ (p+q)^2 * Q := by
  have c : b x y ^ 2 ≤ (p * q * Q)^2 := by
    refine (LinearMap.BilinForm.apply_sq_le_of_symm b hp ⟨fun x y => hs x y⟩ x y).trans ?_
    refine (mul_le_mul hx hy (hp y) (by positivity)).trans_eq ?_
    ring
  have k := abs_le_of_sq_le_sq' c (by positivity)
  have e : b (x+y) (x+y) = b x x + 2 * b x y + b y y := by
    simp only [map_add,LinearMap.add_apply,hs y x]
    ring
  rw [e]
  linarith only [hx,hy,k.2]

/-- A symmetric or antisymmetric operator which is bounded by S for some norm is bounded by S for the form. -/
theorem form_bound (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x) {N : V → ℝ} (N0 : ∀ x, 0 ≤ N x)
    (hN : ∀ x, b x x ≤ N x ^ 2) {L : V →ₗ[ℝ] V} {ε S : ℝ} (hε : ε^2 = 1) (S0 : 0 ≤ S)
    (hL : ∀ x y, b (L x) y = ε * b x (L y)) (hS : ∀ x, N (L x) ≤ S * N x) (x : V) :
    b (L x) (L x) ≤ S^2 * b x x := by
  have it (n : ℕ) : N (L^[n] x) ≤ S^n * N x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hS _).trans (mul_le_mul_of_nonneg_left ih S0)
  refine first_step (a := fun n => b (L^[n] x) (L^[n] x)) (C := N x ^ 2) (fun n => hp _) (sq_nonneg S) ?_ ?_
  · intro n
    simp only [Function.iterate_succ_apply']
    have k := LinearMap.BilinForm.apply_sq_le_of_symm b hp ⟨fun x y => hs x y⟩ (L^[n] x) (L (L (L^[n] x)))
    rw [hL,mul_pow,hε,one_mul]
    exact k
  · intro n
    refine ((hN _).trans (pow_le_pow_left₀ (N0 _) (it n) 2)).trans_eq ?_
    ring

/-- The square of the sum of a symmetric and an antisymmetric operator. The bound has no term of first
order in r. -/
theorem form_square (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x) {P M : V →ₗ[ℝ] V} {S r : ℝ}
    (S0 : 0 ≤ S) (r0 : 0 ≤ r) (hP : ∀ x y, b (P x) y = b x (P y)) (hM : ∀ x y, b (M x) y = -b x (M y))
    (bP : ∀ x, b (P x) (P x) ≤ S^2 * b x x) (bM : ∀ x, b (M x) (M x) ≤ r^2 * b x x) (x : V) :
    b ((P+M) ((P+M) x)) ((P+M) ((P+M) x)) ≤ (S^2 + 5 * r^2)^2 * b x x := by
  obtain ⟨D,hD⟩ : ∃ D, D = P (M x) + M (P x) := ⟨_,rfl⟩
  have b0 := hp x
  have D0 : b x D = 0 := by
    rw [hD,map_add,← hP,← neg_eq_iff_eq_neg.mpr (hM x (P x)),hs (M x)]
    ring
  have PM : b (P (M x)) (P (M x)) ≤ (S*r)^2 * b x x := by
    refine ((bP _).trans (mul_le_mul_of_nonneg_left (bM x) (sq_nonneg S))).trans_eq ?_
    ring
  have MP : b (M (P x)) (M (P x)) ≤ (S*r)^2 * b x x := by
    refine ((bM _).trans (mul_le_mul_of_nonneg_left (bP x) (sq_nonneg r))).trans_eq ?_
    ring
  have DD : b D D ≤ (S*r+S*r)^2 * b x x := by
    rw [hD]
    exact form_add hs hp (by positivity) (by positivity) b0 PM MP
  have main : b (P (P x) + D) (P (P x) + D) ≤ (S^2 + 4 * r^2)^2 * b x x := by
    have q := hp (P (P x) - S^2 • x - D)
    have e1 : b (P (P x)) x = b (P x) (P x) := hP _ _
    have e : b (P (P x) - S^2 • x - D) (P (P x) - S^2 • x - D) =
        b (P (P x)) (P (P x)) - 2 * S^2 * b (P x) (P x) + S^4 * b x x - 2 * b (P (P x)) D + b D D := by
      simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hs D,D0,
        hs x (P (P x)),e1]
      ring
    have f : b (P (P x) + D) (P (P x) + D) = b (P (P x)) (P (P x)) + 2 * b (P (P x)) D + b D D := by
      simp only [map_add,LinearMap.add_apply,hs D (P (P x))]
      ring
    rw [e] at q
    rw [f]
    have g : 0 ≤ r^4 * b x x := by positivity
    nlinarith only [q,DD,bP (P x),g]
  have MM : b (M (M x)) (M (M x)) ≤ (r^2)^2 * b x x := by
    refine ((bM _).trans (mul_le_mul_of_nonneg_left (bM x) (sq_nonneg r))).trans_eq ?_
    ring
  have e : (P+M) ((P+M) x) = (P (P x) + D) + M (M x) := by
    simp only [hD,LinearMap.add_apply,map_add]
    abel
  rw [e]
  refine (form_add hs hp (by positivity) (by positivity) b0 main MM).trans_eq ?_
  ring

/-- The growth of the powers of P+M. -/
theorem form_growth (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x) {N : V → ℝ} (N0 : ∀ x, 0 ≤ N x)
    (hN : ∀ x, b x x ≤ N x ^ 2) {P M : V →ₗ[ℝ] V} {S r : ℝ} (S0 : 0 ≤ S) (r0 : 0 ≤ r)
    (hP : ∀ x y, b (P x) y = b x (P y)) (hM : ∀ x y, b (M x) y = -b x (M y))
    (bP : ∀ x, N (P x) ≤ S * N x) (bM : ∀ x, N (M x) ≤ r * N x) (x : V) (T : ℕ) :
    b ((P+M)^[T] x) ((P+M)^[T] x) ≤ (S+r)^(2 * (T % 2)) * (S^2 + 5 * r^2)^(2 * (T/2)) * b x x := by
  have qP (x : V) : b (P x) (P x) ≤ S^2 * b x x :=
    form_bound hs hp N0 hN (one_pow 2) S0 (fun x y => by rw [hP,one_mul]) bP x
  have qM (x : V) : b (M x) (M x) ≤ r^2 * b x x :=
    form_bound (ε := -1) hs hp N0 hN (by norm_num) r0 (fun x y => by rw [hM,neg_one_mul]) bM x
  have even (n : ℕ) : b ((P+M)^[2*n] x) ((P+M)^[2*n] x) ≤ (S^2 + 5 * r^2)^(2*n) * b x x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by ring,Function.iterate_succ_apply',Function.iterate_succ_apply']
      refine ((form_square hs hp S0 r0 hP hM qP qM _).trans
        (mul_le_mul_of_nonneg_left ih (sq_nonneg _))).trans_eq ?_
      ring
  rcases Nat.mod_two_eq_zero_or_one T with h | h
  · rw [h,mul_zero,pow_zero,one_mul]
    have e : 2 * (T/2) = T := by omega
    have k := even (T/2)
    rwa [e] at k ⊢
  · rw [h,mul_one]
    have e : T = 2 * (T/2) + 1 := by omega
    have k := even (T/2)
    generalize T/2 = n at *
    subst e
    rw [Function.iterate_succ_apply']
    have j := form_add hs hp S0 r0 (hp _) (qP ((P+M)^[2*n] x)) (qM ((P+M)^[2*n] x))
    rw [LinearMap.add_apply]
    refine (j.trans (mul_le_mul_of_nonneg_left k (sq_nonneg _))).trans_eq ?_
    ring

end Form

/-- The numerical bound: the growth is of second order. -/
theorem rate_le (x : ℝ) : Real.cosh x ^ 2 + 5 * Real.sinh x ^ 2 ≤ Real.exp (6 * x^2) := by
  have h := Real.cosh_le_exp_half_sq (2*x)
  rw [Real.cosh_two_mul,show (2*x)^2/2 = 2*x^2 by ring] at h
  have c := Real.cosh_sq x
  have w := Real.add_one_le_exp (2*x^2)
  have e : Real.exp (6*x^2) = Real.exp (2*x^2)^3 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [e]
  generalize Real.exp (2*x^2) = v at *
  have v1 : 1 ≤ v := by nlinarith only [w,sq_nonneg x]
  nlinarith only [h,c,mul_nonneg (sub_nonneg.mpr v1) (sq_nonneg (v-1)),sq_nonneg (v-1),v1]

variable {A : Type*} [CStarAlgebra A]

/-- The product of the translates of exp(zh), carried back with u. -/
def tower (σ : A →⋆ₐ[ℂ] A) (u h : A) (z : ℂ) : ℕ → A
  | 0 => 1
  | T+1 => exp (z • h) * (u * σ (tower σ u h z T) * star u)

/-! ## The exponentials -/

theorem expo_add {a b : A} (h : Commute a b) : exp (a + b) = exp a * exp b :=
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  exp_add_of_commute h

theorem expo_mem (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) {a : A} (h : a ∈ B) : exp a ∈ B :=
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  exp_mem (R := ℂ) hB h

theorem expo_map (φ : A →⋆ₐ[ℂ] A) (a : A) : φ (exp a) = exp (φ a) :=
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  map_exp φ (AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le φ x) a

theorem expo_conj {u : A} (h : star u * u = 1) (h' : u * star u = 1) (a : A) :
    exp (star u * a * u) = star u * exp a * u :=
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  exp_units_conj' ⟨u,star u,h',h⟩ a

/-- The exponential on the line, split into a unitary factor and a positive factor. -/
theorem expo_split (h : A) (r y : ℝ) :
    exp ((r + y * I : ℂ) • h) = exp ((y * I : ℂ) • h) * exp ((r : ℂ) • h) := by
  rw [← expo_add (((Commute.refl h).smul_left _).smul_right _),← add_smul,add_comm]

theorem expo_unitary {h : A} (sa : IsSelfAdjoint h) (y : ℝ) :
    star (exp ((y * I : ℂ) • h)) * exp ((y * I : ℂ) • h) = 1 := by
  rw [star_exp,star_smul,sa.star_eq,← expo_add (((Commute.refl h).smul_left _).smul_right _),← add_smul]
  simp

/-- The hyperbolic functions of h, bounded by those of κ. -/
theorem cosh_sinh_le [Nontrivial A] {h : A} (sa : IsSelfAdjoint h) {κ : ℝ} (hκ : ‖h‖ ≤ κ) :
    ∃ c s : A, ‖c‖ ≤ Real.cosh κ ∧ ‖s‖ ≤ Real.sinh κ ∧ star c = c ∧ star s = s ∧
      exp h = c + s ∧ exp (-h) = c - s := by
  have k0 : 0 ≤ κ := (norm_nonneg h).trans hκ
  have sp (x : ℝ) (hx : x ∈ spectrum ℝ h) : |x| ≤ κ := (spectrum.norm_le_norm_of_mem hx).trans hκ
  have ch : Continuous Real.cosh := Real.continuous_cosh
  have sh : Continuous Real.sinh := Real.continuous_sinh
  have e1 : exp h = cfc Real.cosh h + cfc Real.sinh h := by
    rw [← cfc_add h Real.cosh Real.sinh,← CFC.real_exp_eq_normedSpace_exp]
    simp only [Real.cosh_add_sinh]
  have e2 : exp (-h) = cfc Real.cosh h - cfc Real.sinh h := by
    rw [← cfc_sub Real.cosh Real.sinh h,← CFC.real_exp_eq_normedSpace_exp sa.neg,← cfc_comp_neg Real.exp h]
    simp only [Real.cosh_sub_sinh]
  refine ⟨cfc Real.cosh h,cfc Real.sinh h,?_,?_,?_,?_,e1,e2⟩
  · refine norm_cfc_le (Real.cosh_pos κ).le fun x hx => ?_
    rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos x),Real.cosh_le_cosh,abs_of_nonneg k0]
    exact sp x hx
  · refine norm_cfc_le (Real.sinh_nonneg_iff.mpr k0) fun x hx => ?_
    rw [Real.norm_eq_abs,Real.abs_sinh,Real.sinh_le_sinh]
    exact sp x hx
  · exact (cfc_predicate Real.cosh h).star_eq
  · exact (cfc_predicate Real.sinh h).star_eq

/-! ## The norm of level 0 -/

theorem norm_sand (s : State A) {a c : A} {α γ : ℝ} (ha : ‖a‖ ≤ α) (hc : ‖c‖ ≤ γ) (X : A) :
    s.trace.norm 0 (a * X * c) ≤ α * γ * s.trace.norm 0 X := by
  have n0 := s.trace.norm_nonneg 0 X
  refine (s.norm_mul_le_right 0 _ _).trans ?_
  have h1 := (s.norm_mul_le 0 a X).trans (mul_le_mul_of_nonneg_right ha n0)
  have α0 := (norm_nonneg a).trans ha
  refine (mul_le_mul h1 hc (norm_nonneg c) (mul_nonneg α0 n0)).trans_eq ?_
  ring

theorem norm_conj (s : State A) {W : A} (hW : star W * W = 1) (X : A) :
    s.trace.norm 0 (W * X * star W) = s.trace.norm 0 X := by
  rw [s.trace.norm_right (by rwa [star_star]),s.trace.norm_left hW]

/-- The symmetric part. -/
theorem norm_plus (s : State A) {W c d : A} (hW : star W * W = 1) (hc : star c = c) (hd : star d = d)
    {α β : ℝ} (nc : ‖c‖ ≤ α) (nd : ‖d‖ ≤ β) (X : A) :
    s.trace.norm 0 ((1/2 : ℝ) • (W * (c + d) * X * star (W * (c + d)) +
      W * (c - d) * X * star (W * (c - d)))) ≤
      (α^2 + β^2) * s.trace.norm 0 X := by
  have e : (1/2 : ℝ) • (W * (c + d) * X * star (W * (c + d)) + W * (c - d) * X * star (W * (c - d))) =
      W * (c * X * c + d * X * d) * star W := by
    rw [star_mul,star_mul,star_add,star_sub,hc,hd]
    have f : W * (c + d) * X * ((c + d) * star W) + W * (c - d) * X * ((c - d) * star W) =
        (2:ℝ) • (W * (c * X * c + d * X * d) * star W) := by
      rw [two_smul]
      noncomm_ring
    rw [f,smul_smul]
    norm_num
  rw [e,norm_conj s hW]
  refine (s.trace.norm_add 0 _ _).trans ?_
  have h1 := norm_sand s nc nc X
  have h2 := norm_sand s nd nd X
  nlinarith only [h1,h2]

/-- The antisymmetric part. -/
theorem norm_minus (s : State A) {W c d : A} (hW : star W * W = 1) (hc : star c = c) (hd : star d = d)
    {α β : ℝ} (nc : ‖c‖ ≤ α) (nd : ‖d‖ ≤ β) (X : A) :
    s.trace.norm 0 ((1/2 : ℝ) • (W * (c + d) * X * star (W * (c + d)) -
      W * (c - d) * X * star (W * (c - d)))) ≤
      2 * β * α * s.trace.norm 0 X := by
  have e : (1/2 : ℝ) • (W * (c + d) * X * star (W * (c + d)) - W * (c - d) * X * star (W * (c - d))) =
      W * (c * X * d + d * X * c) * star W := by
    rw [star_mul,star_mul,star_add,star_sub,hc,hd]
    have f : W * (c + d) * X * ((c + d) * star W) - W * (c - d) * X * ((c - d) * star W) =
        (2:ℝ) • (W * (c * X * d + d * X * c) * star W) := by
      rw [two_smul]
      noncomm_ring
    rw [f,smul_smul]
    norm_num
  rw [e,norm_conj s hW]
  refine (s.trace.norm_add 0 _ _).trans ?_
  have h1 := norm_sand s nc nd X
  have h2 := norm_sand s nd nc X
  nlinarith only [h1,h2]

/-! ## The form of the mirror and the transfer operator -/

section Transfer
variable {s : State A} (m : Mirror s)

/-- The real part of the form ⟨F,H⟩ = τ(θ(F)*H) on the functions on one side of the mirror. -/
def form : m.half →ₗ[ℝ] m.half →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F H => s.trace.map (star (m.θ F) * H))
    (fun F F' H => by simp [add_mul])
    (fun r F H => by
      have e : m.θ ((r • F : m.half) : A) = r • m.θ F := by
        change m.θ (((r:ℂ)) • (F : A)) = _
        rw [_root_.map_smul]
        rfl
      rw [e,star_smul,star_trivial,smul_mul_assoc,_root_.map_smul])
    (fun F H H' => by simp [mul_add])
    (fun r F H => by
      change s.trace.map (star (m.θ F) * (r • (H : A))) = _
      rw [mul_smul_comm,_root_.map_smul])

theorem form_apply (F H : m.half) : form m F H = s.trace.map (star (m.θ F) * H) := rfl

theorem trace_θ (a : A) : s.trace.map (m.θ a) = s.trace.map a := congrArg Complex.re (m.θ_map a)

theorem trace_σ (a : A) : s.trace.map (m.σ a) = s.trace.map a := congrArg Complex.re (m.σ_map a)

theorem form_symm (F H : m.half) : form m F H = form m H F := by
  rw [form_apply,form_apply,s.trace.swap,← trace_θ m,map_mul,map_star,m.θθ]

theorem form_le (F : m.half) : form m F F ≤ s.trace.norm 0 (F : A) ^ 2 := by
  rw [form_apply,pow_two]
  refine (s.trace.map_le _ _).trans_eq ?_
  rw [norm_star_hom s m.θ_map]

/-- F ↦ e (u σ(F) u*) e*. -/
def flow (e u : m.half) : m.half →ₗ[ℝ] m.half where
  toFun F := e * (u * ⟨m.σ F,m.up F F.2⟩ * star u) * star e
  map_add' F G := by
    apply Subtype.ext
    simp [mul_add,add_mul]
  map_smul' r F := by
    apply Subtype.ext
    have k : m.σ ((r • F : m.half) : A) = r • m.σ F := by
      change m.σ (((r:ℂ)) • (F : A)) = _
      rw [_root_.map_smul]
      rfl
    change (e : A) * (u * m.σ ((r • F : m.half) : A) * star (u : A)) * star (e : A) =
      r • ((e : A) * (u * m.σ F * star (u : A)) * star (e : A))
    rw [k]
    simp only [mul_smul_comm,smul_mul_assoc]

theorem flow_apply (e u F : m.half) :
    ((flow m e u F : m.half) : A) = e * (u * m.σ F * star (u : A)) * star (e : A) := rfl

/-- The adjoint of the transfer operator. -/
theorem flow_adjoint {e e' u : m.half} (uu' : (u : A) * star (u : A) = 1) (ru : m.σ (m.θ u) = star (u : A))
    (re : m.σ (m.θ e) = star (u : A) * star (e' : A) * u) (F H : m.half) :
    form m F (flow m e u H) = form m (flow m e' u F) H := by
  have r2 : m.σ (m.θ (m.σ H)) = m.θ H := by simpa only [m.θθ] using m.σθ (m.θ H)
  have L : form m F (flow m e u H) = s.trace.map (star (m.σ F) *
      ((star (u : A) * star (e' : A) * u) * (star (u : A) * m.θ H * u) *
        star (star (u : A) * star (e' : A) * u))) := by
    rw [form_apply,flow_apply,← trace_θ m,← trace_σ m]
    simp only [map_mul,map_star,m.θθ,ru,re,r2,star_star]
  have R : form m (flow m e' u F) H =
      s.trace.map (star (e' * (u * m.σ F * star (u : A)) * star (e' : A)) * m.θ H) := by
    rw [form_apply,flow_apply,← trace_θ m]
    simp only [map_mul,map_star,m.θθ]
  rw [L,R]
  simp only [star_mul,star_star]
  have c1 (x : A) : (u : A) * (star (u : A) * x) = x := by rw [← mul_assoc,uu',one_mul]
  simp only [mul_assoc,c1]
  have k := s.trace.comm (star (m.σ F) * (star (u : A) * (star (e' : A) * m.θ H))) (e' * u)
  simpa only [mul_assoc] using k

/-- The tower and the powers of the transfer operator. -/
theorem tower_flow {u h : A} {z : ℂ} {E U : m.half} (hE : (E : A) = exp (z • h)) (hU : (U : A) = u)
    (uu : star u * u = 1) (T : ℕ) :
    tower m.σ u h z T * star (tower m.σ u h z T) = (((flow m E U)^[T] 1 : m.half) : A) := by
  induction T with
  | zero => simp [tower]
  | succ T ih =>
    rw [Function.iterate_succ_apply',flow_apply,← ih,hE,hU]
    have c1 (x : A) : star u * (u * x) = x := by rw [← mul_assoc,uu,one_mul]
    simp only [tower,star_mul,star_star,map_mul,map_star,mul_assoc,c1]

end Transfer

/-- The bound for the growth of the transfer operator. -/
theorem growth_le {κ : ℝ} (k1 : 2 * κ ≤ 1) (T : ℕ) :
    (Real.cosh (2*κ) + Real.sinh (2*κ))^(2 * (T % 2)) *
      (Real.cosh (2*κ)^2 + 5 * Real.sinh (2*κ)^2)^(2 * (T/2)) ≤ Real.exp (1 + 17 * κ^2 * T)^2 := by
  have h1 : (Real.cosh (2*κ) + Real.sinh (2*κ))^(2 * (T % 2)) ≤ Real.exp 1 ^ 2 := by
    rw [Real.cosh_add_sinh]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr k1) _).trans ?_
    exact pow_le_pow_right₀ (Real.one_le_exp zero_le_one) (by omega)
  have h2 : (Real.cosh (2*κ)^2 + 5 * Real.sinh (2*κ)^2)^(2 * (T/2)) ≤ Real.exp (17 * κ^2 * T)^2 := by
    refine (pow_le_pow_left₀ (by positivity) (rate_le (2*κ)) _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have i : ((2 * (T/2) : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr (by omega)
    have t0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
    push_cast at i ⊢
    nlinarith only [mul_le_mul_of_nonneg_right i (sq_nonneg κ),mul_nonneg t0 (sq_nonneg κ)]
  rw [Real.exp_add,mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The bound on the edge of the strip.** Let u be unitary and h self-adjoint with ‖h‖ ≤ κ ≤ 1/2, and let
the reflection of the first step map u to u* and h to -u*hu. Then for z = 1 + iy the square of the L² norm
of the tower of T factors is at most exp(1 + 17κ²T). -/
theorem _root_.Theory.TraceState.Mirror.edge {s : State A} (m : Mirror s) {u h : A} (o : m.Odd u h)
    (sa : IsSelfAdjoint h) {κ : ℝ} (hκ : ‖h‖ ≤ κ) (k1 : 2 * κ ≤ 1) (y : ℝ) (T : ℕ) :
    s.trace.norm 0 (tower m.σ u h (1 + y * I) T) ^ 2 ≤ Real.exp (1 + 17 * κ^2 * T) := by
  have : Nontrivial A := ⟨⟨1,0,fun e => by simpa [e] using s.one⟩⟩
  have k0 : 0 ≤ κ := (norm_nonneg h).trans hκ
  have mem (z : ℂ) : exp (z • h) ∈ m.half := expo_mem m.half m.closed (m.half.smul_mem o.hh z)
  let U : m.half := ⟨u,o.hu⟩
  let E : m.half := ⟨exp ((1 + y * I : ℂ) • h),mem _⟩
  let E' : m.half := ⟨exp ((-1 + y * I : ℂ) • h),mem _⟩
  -- the reflection of the first step maps exp(zh) to u* exp(-zh) u
  have re (z : ℂ) : m.σ (m.θ (exp (z • h))) = star u * exp ((-z) • h) * u := by
    rw [expo_map,expo_map,_root_.map_smul,_root_.map_smul,o.rh,← expo_conj o.uu o.uu']
    congr 1
    simp only [smul_neg,neg_smul,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
  have st (z : ℂ) : star (exp (z • h)) = exp (star z • h) := by rw [star_exp,star_smul,sa.star_eq]
  have adj (F H : m.half) : form m F (flow m E U H) = form m (flow m E' U F) H := by
    refine flow_adjoint m o.uu' o.ru ?_ F H
    change m.σ (m.θ (exp ((1 + y * I : ℂ) • h))) = star u * star (exp ((-1 + y * I : ℂ) • h)) * u
    rw [re,st]
    simp [add_comm]
  have adj' (F H : m.half) : form m F (flow m E' U H) = form m (flow m E U F) H := by
    rw [form_symm,← adj,form_symm]
  -- the symmetric and the antisymmetric part
  let P : m.half →ₗ[ℝ] m.half := (1/2 : ℝ) • (flow m E U + flow m E' U)
  let M : m.half →ₗ[ℝ] m.half := (1/2 : ℝ) • (flow m E U - flow m E' U)
  have PM : P + M = flow m E U := by
    simp only [P,M]
    module
  have hP (F H : m.half) : form m (P F) H = form m F (P H) := by
    simp only [P,LinearMap.smul_apply,LinearMap.add_apply,_root_.map_smul,map_add,adj,adj']
    ring
  have hM (F H : m.half) : form m (M F) H = -form m F (M H) := by
    simp only [M,LinearMap.smul_apply,LinearMap.sub_apply,_root_.map_smul,map_sub,adj,adj',smul_eq_mul]
    ring
  obtain ⟨c,d,nc,nd,hc,hd,ep,em⟩ := cosh_sinh_le sa hκ
  let W := exp ((y * I : ℂ) • h)
  have hW : star W * W = 1 := expo_unitary sa y
  have eE : (E : A) = W * (c + d) := by
    have k := expo_split h 1 y
    rwa [ofReal_one,one_smul,ep] at k
  have eE' : (E' : A) = W * (c - d) := by
    have k := expo_split h (-1) y
    rwa [ofReal_neg,ofReal_one,neg_one_smul,em] at k
  have nX (F : m.half) : s.trace.norm 0 (u * m.σ F * star u) = s.trace.norm 0 (F : A) := by
    rw [norm_conj s o.uu,norm_star_hom s m.σ_map]
  have bP (F : m.half) : s.trace.norm 0 (P F : A) ≤ Real.cosh (2*κ) * s.trace.norm 0 (F : A) := by
    have k := norm_plus s hW hc hd nc nd (u * m.σ F * star u)
    rwa [nX,← eE,← eE',← Real.cosh_two_mul] at k
  have bM (F : m.half) : s.trace.norm 0 (M F : A) ≤ Real.sinh (2*κ) * s.trace.norm 0 (F : A) := by
    have k := norm_minus s hW hc hd nc nd (u * m.σ F * star u)
    rwa [nX,← eE,← eE',← Real.sinh_two_mul] at k
  have hp (F : m.half) : 0 ≤ form m F F := m.pos F F.2
  have f1 : form m 1 1 = 1 := by
    rw [form_apply]
    simp [s.trace.one]
  have g := form_growth (form_symm m) hp (N := fun F => s.trace.norm 0 (F : A))
    (fun F => s.trace.norm_nonneg _ _) (form_le m) (Real.cosh_pos (2*κ)).le
    (Real.sinh_nonneg_iff.mpr (by linarith only [k0])) hP hM bP bM 1 T
  rw [PM,f1,mul_one] at g
  have v : s.trace.norm 0 (tower m.σ u h (1 + y * I) T) ^ 2 = form m 1 ((flow m E U)^[T] 1) := by
    rw [s.trace.norm_zero_sq,s.trace.comm,tower_flow m (E := E) (U := U) rfl rfl o.uu,form_apply]
    simp
  rw [v]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  have cs := LinearMap.BilinForm.apply_sq_le_of_symm (form m) hp ⟨fun F H => form_symm m F H⟩ 1
    ((flow m E U)^[T] 1)
  rw [f1,one_mul] at cs
  exact cs.trans (g.trans (growth_le k1 T))

end
end Theory.TraceEdge
