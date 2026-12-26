import math.TraceGolden
import math.TraceEdge

/-!
# Sums along an axis: bounded summands

The sum of T translates of an odd element f, carried back along the axis, grows only like √T. Its norm in L^q is at
most a universal constant times √(qT) times the operator norm of f, if f is self-adjoint. The proof bounds the
exponential moments of the sum by the Golden-Thompson inequality and the bound on the edge of the strip.
-/

set_option autoImplicit false

namespace Theory.TraceWalk
open Complex NormedSpace Finset Theory.TraceNorm Theory.TraceState Theory.TraceGolden Theory.TraceEdge
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The step of the walk: shift, then conjugate with the unitary element u. -/
def step (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) : A →⋆ₐ[ℂ] A where
  toFun a := u * σ a * star u
  map_one' := by rw [map_one,mul_one,hu']
  map_mul' a b := by
    have e : u * σ a * star u * (u * σ b * star u) = u * σ a * (star u * u) * σ b * star u := by
      simp only [mul_assoc]
    rw [e,hu,mul_one,map_mul]
    simp only [mul_assoc]
  map_zero' := by rw [map_zero,mul_zero,zero_mul]
  map_add' a b := by rw [map_add,mul_add,add_mul]
  commutes' r := by
    rw [AlgHomClass.commutes,← Algebra.commutes,mul_assoc,hu',mul_one]
  map_star' a := by rw [map_star,star_mul,star_mul,star_star,mul_assoc]

theorem step_apply (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) (a : A) :
    step σ hu hu' a = u * σ a * star u := rfl

/-- The orbit of h under a homomorphism. -/
def orbit (φ : A →⋆ₐ[ℂ] A) (h : A) : ℕ → A
  | 0 => h
  | t+1 => φ (orbit φ h t)

theorem orbit_selfAdjoint (φ : A →⋆ₐ[ℂ] A) {h : A} (sa : IsSelfAdjoint h) (t : ℕ) :
    IsSelfAdjoint (orbit φ h t) := by
  induction t with
  | zero => exact sa
  | succ t ih => exact ih.map φ

theorem orbit_smul (φ : A →⋆ₐ[ℂ] A) (c : ℂ) (h : A) (t : ℕ) : orbit φ (c • h) t = c • orbit φ h t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [orbit,ih,map_smul]

theorem norm_orbit_le (φ : A →⋆ₐ[ℂ] A) (h : A) (t : ℕ) : ‖orbit φ h t‖ ≤ ‖h‖ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans ih

/-- A homomorphism maps the product to the product of the images. -/
theorem map_product (φ : A →⋆ₐ[ℂ] A) (g : ℕ → A) (z : ℂ) (T : ℕ) :
    φ (product g z T) = product (fun t => φ (g t)) z T := by
  induction T with
  | zero => exact map_one φ
  | succ T ih =>
    have c : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le φ a
    let _ := NormedAlgebra.restrictScalars ℚ ℂ A
    have e : φ (exp (z • g T)) = exp (z • φ (g T)) := by
      rw [map_exp φ c,map_smul]
    simp only [product,map_mul,ih,e]

/-- The first factor of the product. -/
theorem product_succ (g : ℕ → A) (z : ℂ) (T : ℕ) :
    product g z (T+1) = exp (z • g 0) * product (fun t => g (t+1)) z T := by
  induction T with
  | zero => simp only [product,one_mul,mul_one]
  | succ T ih => rw [product,ih,mul_assoc,product]

theorem product_orbit (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) (h : A) (z : ℂ)
    (T : ℕ) : product (orbit (step σ hu hu') h) z T = tower σ u h z T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [product_succ,tower,← ih,← step_apply σ hu hu',map_product]
    rfl

theorem walk_orbit (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) (f : A) (T : ℕ) :
    walk σ u u f T = ∑ t ∈ range T, orbit (step σ hu hu') f t := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [sum_range_succ',walk,ih,← step_apply σ hu hu',map_sum,add_comm]
    rfl

theorem walk_selfAdjoint (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) {f : A}
    (sa : IsSelfAdjoint f) (T : ℕ) : IsSelfAdjoint (walk σ u u f T) := by
  rw [walk_orbit σ hu hu']
  exact isSelfAdjoint_sum _ fun t _ => orbit_selfAdjoint _ sa t

theorem norm_walk_le (σ : A →⋆ₐ[ℂ] A) {u : A} (hu : star u * u = 1) (hu' : u * star u = 1) (f : A) (T : ℕ) :
    ‖walk σ u u f T‖ ≤ T * ‖f‖ := by
  rw [walk_orbit σ hu hu']
  refine (norm_sum_le_of_le _ fun t _ => norm_orbit_le _ f t).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

/-- Real multiples of an odd element are odd. -/
theorem odd_smul {s : State A} {m : Mirror s} {u f : A} (o : m.Odd u f) (c : ℂ) : m.Odd u (c • f) where
  hu := o.hu
  uu := o.uu
  uu' := o.uu'
  ru := o.ru
  hh := m.half.smul_mem o.hh c
  rh := by rw [map_smul,map_smul,o.rh,mul_smul_comm,smul_mul_assoc,smul_neg]

/-- **The exponential moments of the walk.** -/
theorem exp_walk {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f) {δ : ℝ}
    (hδ : ‖f‖ ≤ δ) (α : ℝ) (h1 : 2 * (|α| * δ) ≤ 1) (T : ℕ) :
    (s.map (exp (((2 * α : ℝ) : ℂ) • walk m.σ u u f T))).re ≤ Real.exp (1 + 17 * (|α| * δ)^2 * T) := by
  have sa' : IsSelfAdjoint ((α : ℂ) • f) := by
    rw [IsSelfAdjoint,star_smul,sa.star_eq,Complex.star_def,Complex.conj_ofReal]
  have k : ‖(α : ℂ) • f‖ ≤ |α| * δ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
  have g := golden s (orbit_selfAdjoint (step m.σ o.uu o.uu') sa') T
    (M := Real.exp (1 + 17 * (|α| * δ)^2 * T)) fun y => by
      rw [product_orbit]
      exact m.edge (odd_smul o _) sa' k h1 y T
  have e : (2:ℂ) • ∑ t ∈ range T, orbit (step m.σ o.uu o.uu') ((α : ℂ) • f) t =
      ((2 * α : ℝ) : ℂ) • walk m.σ u u f T := by
    simp only [orbit_smul]
    rw [walk_orbit m.σ o.uu o.uu',← smul_sum,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rwa [e] at g

/-- One even power is bounded by the exponential series: x^(2j)/(2j)! ≤ (e^x + e^(-x))/2 under the trace. -/
theorem pow_le_exp (s : State A) {x : A} (sa : IsSelfAdjoint x) (j : ℕ) :
    2 * (s.map (x^(2*j))).re / (2*j).factorial ≤ (s.map (exp x)).re + (s.map (exp (-x))).re := by
  have S (y : A) : HasSum (fun k : ℕ => (s.map (y^k)).re / k.factorial) (s.map (exp y)).re := by
    have h := (exp_series_hasSum_exp' (𝕂 := ℂ) y).mapL (Complex.reCLM.comp (s.map.restrictScalars ℝ))
    refine h.congr_fun fun k => ?_
    change _ = (s.map ((k.factorial⁻¹ : ℂ) • y^k)).re
    rw [_root_.map_smul,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
      div_eq_inv_mul]
  have H := (S x).add (S (-x))
  have e (k : ℕ) : (s.map (x^k)).re / k.factorial + (s.map ((-x)^k)).re / k.factorial =
      (1 + (-1)^k) * (s.map (x^k)).re / k.factorial := by
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_pow,h.neg_one_pow]
      ring
    · rw [h.neg_pow,h.neg_one_pow,map_neg,Complex.neg_re]
      ring
  have p (k : ℕ) : 0 ≤ (s.map (x^k)).re / k.factorial + (s.map ((-x)^k)).re / k.factorial := by
    rw [e]
    rcases Nat.even_or_odd' k with ⟨i,h | h⟩
    · have q := s.pos (x^i)
      rw [star_pow,sa.star_eq,← pow_add,← two_mul,← h] at q
      rw [h,pow_mul (-1 : ℝ),neg_one_sq,one_pow,← h]
      positivity
    · rw [h,pow_succ (-1 : ℝ),pow_mul,neg_one_sq,one_pow]
      norm_num
  have q := le_hasSum H (2*j) fun k _ => p k
  rw [e,pow_mul (-1 : ℝ),neg_one_sq,one_pow] at q
  linarith only [q]

/-- The power of the norm of the walk is bounded by the exponential moments. -/
theorem norm_walk_pow {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f) {δ : ℝ}
    (hδ : ‖f‖ ≤ δ) {α : ℝ} (α0 : 0 ≤ α) (h1 : 2 * (α * δ) ≤ 1) (n T : ℕ) :
    (2 * α * s.trace.norm n (walk m.σ u u f T))^2^(n+1) ≤
      (2^(n+1)).factorial * Real.exp (1 + 17 * (α * δ)^2 * T) := by
  set S := walk m.σ u u f T with hS
  have sS : IsSelfAdjoint S := walk_selfAdjoint m.σ o.uu o.uu' sa T
  have a0 := abs_of_nonneg α0
  have h2 := exp_walk m o sa hδ α (by rwa [a0]) T
  have h3 := exp_walk m o sa hδ (-α) (by rwa [abs_neg,a0]) T
  rw [a0,← hS] at h2
  rw [abs_neg,a0,← hS,mul_neg,Complex.ofReal_neg,neg_smul] at h3
  have sX : IsSelfAdjoint (((2 * α : ℝ) : ℂ) • S) := by
    rw [IsSelfAdjoint,star_smul,sS.star_eq,Complex.star_def,Complex.conj_ofReal]
  have h := pow_le_exp s sX (2^n)
  have e : (s.map ((((2 * α : ℝ) : ℂ) • S)^(2*2^n))).re = (2 * α * s.trace.norm n S)^2^(n+1) := by
    rw [mul_pow,s.trace.norm_pow,s.trace_map,sS.star_eq,← pow_two,← pow_mul,← pow_succ',smul_pow,
      _root_.map_smul,← Complex.ofReal_pow,smul_eq_mul,Complex.re_ofReal_mul]
  rw [e,← pow_succ'] at h
  have F : (0:ℝ) < (2^(n+1)).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ F] at h
  have k := mul_le_mul_of_nonneg_right (add_le_add h2 h3) F.le
  linarith only [h,k]

theorem exp_const : Real.exp (19/4) ≤ 120 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  have e : Real.exp (19/4)^4 = Real.exp 1^19 := by
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    norm_num
  rw [e]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans (by norm_num)

/-- **The square root law for bounded self-adjoint summands.** -/
theorem _root_.Theory.TraceState.Mirror.walk_bounded {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f)
    (sa : IsSelfAdjoint f) {δ : ℝ} (hδ : ‖f‖ ≤ δ) (n T : ℕ) :
    s.trace.norm n (walk m.σ u u f T) ≤ 120 * √(2^(n+1) * T) * δ := by
  have δ0 : 0 ≤ δ := (norm_nonneg f).trans hδ
  have b := (s.norm_le_norm n (walk m.σ u u f T)).trans (norm_walk_le m.σ o.uu o.uu' f T)
  have b' := b.trans (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg T))
  have Q2 : (2:ℝ) ≤ 2^(n+1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  rcases δ0.eq_or_lt with z | δ1
  · rw [← z,mul_zero] at b' ⊢
    exact b'
  rcases le_or_gt ((2:ℝ)^(n+1)) T with c | c
  · -- the exponential moments with 2αδ = √(q/T)
    have T1 : (0:ℝ) < T := by linarith only [c,Q2]
    set Q : ℝ := 2^(n+1) with hQ
    have Q0 : 0 < Q := by linarith only [Q2]
    set r := √(Q / T) with hr
    have r0 : 0 < r := Real.sqrt_pos.mpr (div_pos Q0 T1)
    have r1 : r ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one T1).mpr c)
    have r2 : r^2 * T = Q := by rw [hr,Real.sq_sqrt (div_pos Q0 T1).le,div_mul_cancel₀ _ T1.ne']
    have αδ : r / (2 * δ) * δ = r / 2 := by field_simp
    have h := norm_walk_pow m o sa hδ (α := r / (2 * δ)) (by positivity) (by rw [αδ]; linarith only [r1]) n T
    set N := s.trace.norm n (walk m.σ u u f T)
    have F : ((2^(n+1)).factorial : ℝ) ≤ Q^2^(n+1) := by
      have := Nat.factorial_le_pow (2^(n+1))
      rw [hQ]
      exact_mod_cast this
    have E : Real.exp (1 + 17 * (r / (2 * δ) * δ)^2 * T) ≤ Real.exp (19/4)^2^(n+1) := by
      rw [← Real.exp_natCast_mul,αδ]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      rw [← hQ]
      linarith only [r2,Q2]
    have k : 2 * (r / (2 * δ)) * N ≤ Q * Real.exp (19/4) := by
      refine Trace.norm_le_of_pow (n := n) (by positivity) (h.trans ?_)
      rw [mul_pow Q]
      exact mul_le_mul F E (Real.exp_pos _).le (by positivity)
    have k' : r * N ≤ 120 * Q * δ := by
      have e : 2 * (r / (2 * δ)) * N = r * N / δ := by field_simp
      rw [e,div_le_iff₀ δ1] at k
      refine k.trans (mul_le_mul_of_nonneg_right ?_ δ0)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right exp_const Q0.le
    have q : r * √(Q * T) = Q := by
      rw [hr,← Real.sqrt_mul (div_pos Q0 T1).le]
      have e : Q / T * (Q * T) = Q^2 := by field_simp
      rw [e,Real.sqrt_sq Q0.le]
    refine le_of_mul_le_mul_left ?_ r0
    refine k'.trans_eq ?_
    linear_combination (-120 * δ) * q
  · have t : (T:ℝ) ≤ √(2^(n+1) * T) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right c.le T0
    refine b'.trans (mul_le_mul_of_nonneg_right ?_ δ0)
    linarith only [t,Real.sqrt_nonneg ((2:ℝ)^(n+1) * T)]

end
end Theory.TraceWalk
