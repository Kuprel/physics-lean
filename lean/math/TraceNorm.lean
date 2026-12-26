import Mathlib
import math.Irreducible

/-!
# The norms of a trace

Let τ be a positive normalised trace on a *-algebra A, for example the expectation of the normalised
trace of a random matrix. The norm of level n is the norm in L^p(τ) with the exponent p = 2^(n+1). We
define it by recursion: ‖a‖ = √τ(a* a) for n = 0, and the norm of level n+1 of a is the square root of
the norm of level n of a* a. So no functional calculus is needed.

* `Trace.norm_mul`: ‖ab‖_p ≤ ‖a‖_(2p) ‖b‖_(2p).
* `Trace.norm_add`: the triangle inequality.
* `Trace.norm_mono`: ‖a‖_p ≤ ‖a‖_(2p).
* `Trace.Contracts.left`, `Trace.Contracts.right`: a contraction does not increase the norms.
* `Trace.two_point`: ‖a+b‖² + ‖a-b‖² ≤ 2‖a‖² + 2(p-1)‖b‖², the inequality of Ball, Carlen and Lieb for
  these exponents.

No constant depends on the algebra. In particular nothing depends on the size of the matrices.
-/

set_option autoImplicit false

namespace Theory.TraceNorm
noncomputable section

/-- A positive normalised trace with real values on a real *-algebra. -/
structure Trace (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] where
  map : A →ₗ[ℝ] ℝ
  comm : ∀ a b, map (a * b) = map (b * a)
  map_star : ∀ a, map (star a) = map a
  pos : ∀ a, 0 ≤ map (star a * a)
  one : map 1 = 1

namespace Trace
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (t : Trace A)

/-- The norm of level n. The exponent is 2^(n+1). -/
def norm : ℕ → A → ℝ
  | 0, a => √(t.map (star a * a))
  | n+1, a => √(norm n (star a * a))

theorem norm_nonneg (n : ℕ) (a : A) : 0 ≤ t.norm n a := by
  cases n <;> exact Real.sqrt_nonneg _

theorem norm_zero_sq (a : A) : t.norm 0 a ^ 2 = t.map (star a * a) := Real.sq_sqrt (t.pos a)

theorem norm_succ_sq (n : ℕ) (a : A) : t.norm (n+1) a ^ 2 = t.norm n (star a * a) :=
  Real.sq_sqrt (t.norm_nonneg n _)

theorem swap (a b : A) : t.map (star b * a) = t.map (star a * b) := by
  rw [← t.map_star (star b * a),star_mul,star_star]

/-- The powers of the norms are traces. -/
theorem norm_pow (n : ℕ) (a : A) : t.norm n a ^ 2^(n+1) = t.map ((star a * a)^2^n) := by
  induction n generalizing a with
  | zero => simpa using t.norm_zero_sq a
  | succ n ih =>
    rw [pow_succ' 2 (n+1),pow_mul,t.norm_succ_sq,ih,star_mul,star_star,← pow_two,← pow_mul,
      ← pow_succ' 2 n]

theorem map_mul_pow (a b : A) (k : ℕ) : t.map ((a * b)^k) = t.map ((b * a)^k) := by
  cases k with
  | zero => simp
  | succ k =>
    have e : (a * b)^(k+1) = a * ((b * a)^k * b) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,ih,pow_succ (b * a) k]
        noncomm_ring
    rw [e,t.comm,mul_assoc,← pow_succ]

theorem pow_two_ne (n : ℕ) : 2^(n+1) ≠ 0 := pow_ne_zero _ two_ne_zero

theorem norm_le_of_pow {n : ℕ} {x y : ℝ} (hy : 0 ≤ y) (h : x^2^(n+1) ≤ y^2^(n+1)) : x ≤ y :=
  le_of_pow_le_pow_left₀ (pow_two_ne n) hy h

theorem norm_star (n : ℕ) (a : A) : t.norm n (star a) = t.norm n a := by
  have e : t.norm n (star a) ^ 2^(n+1) = t.norm n a ^ 2^(n+1) := by
    rw [t.norm_pow,t.norm_pow,star_star,t.map_mul_pow]
  exact le_antisymm (norm_le_of_pow (t.norm_nonneg n _) e.le) (norm_le_of_pow (t.norm_nonneg n _) e.ge)

theorem norm_neg (n : ℕ) (a : A) : t.norm n (-a) = t.norm n a := by
  cases n <;> simp only [norm,star_neg,neg_mul_neg]

@[simp] theorem norm_one (n : ℕ) : t.norm n 1 = 1 := by
  induction n with
  | zero => simp [norm,t.one]
  | succ n ih => simp [norm,ih]

@[simp] theorem norm_zero (n : ℕ) : t.norm n 0 = 0 := by
  induction n with
  | zero => simp [norm]
  | succ n ih => simp [norm,ih]

/-- The Cauchy-Schwarz inequality. -/
theorem abs_map_le [StarModule ℝ A] (a b : A) : |t.map (star a * b)| ≤ t.norm 0 a * t.norm 0 b := by
  have q (r : ℝ) : 0 ≤ t.map (star a * a) * (r * r) + 2 * t.map (star a * b) * r + t.map (star b * b) := by
    have p := t.pos (r • a + b)
    have e : star (r • a + b) * (r • a + b) =
        (r * r) • (star a * a) + r • (star a * b) + r • (star b * a) + star b * b := by
      simp only [star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
      module
    rw [e] at p
    simp only [map_add,map_smul,smul_eq_mul,t.swap] at p
    linarith only [p]
  have d := discrim_le_zero q
  unfold discrim at d
  have m : t.norm 0 a * t.norm 0 b = √(t.map (star a * a) * t.map (star b * b)) :=
    (Real.sqrt_mul (t.pos a) _).symm
  rw [m]
  exact Real.abs_le_sqrt (by linarith only [d])

theorem map_le [StarModule ℝ A] (a b : A) : t.map (star a * b) ≤ t.norm 0 a * t.norm 0 b :=
  (le_abs_self _).trans (t.abs_map_le a b)

/-- Hoelder's inequality, and the trace of a power, by a common induction. -/
theorem mul_and_pow [StarModule ℝ A] (n : ℕ) :
    (∀ a b, t.norm n (a * b) ≤ t.norm (n+1) a * t.norm (n+1) b) ∧
      ∀ a, |t.map (a^2^(n+1))| ≤ t.norm n a ^ 2^(n+1) := by
  induction n with
  | zero =>
    constructor
    · intro a b
      refine norm_le_of_pow (n := 0) (mul_nonneg (t.norm_nonneg _ _) (t.norm_nonneg _ _)) ?_
      have e : t.map (star (a * b) * (a * b)) = t.map (star (star a * a) * (star (star b) * star b)) := by
        rw [star_mul,mul_assoc,t.comm]
        simp only [star_mul,star_star,mul_assoc]
      calc t.norm 0 (a * b)^2^(0+1) = t.map (star (a * b) * (a * b)) := by
            rw [zero_add,pow_one]
            exact t.norm_zero_sq _
        _ ≤ t.norm 0 (star a * a) * t.norm 0 (star (star b) * star b) := e.trans_le (t.map_le _ _)
        _ = t.norm (0+1) a^2 * t.norm (0+1) (star b)^2 := by rw [t.norm_succ_sq,t.norm_succ_sq]
        _ = _ := by rw [t.norm_star]; ring
    · intro a
      have h := t.abs_map_le (star a) a
      rw [star_star,t.norm_star] at h
      simpa [pow_two] using h
  | succ n ih =>
    obtain ⟨H,P⟩ := ih
    constructor
    · intro a b
      refine norm_le_of_pow (n := n+1) (mul_nonneg (t.norm_nonneg _ _) (t.norm_nonneg _ _)) ?_
      have e : t.map ((star (a * b) * (a * b))^2^(n+1)) =
          t.map (((star a * a) * (star (star b) * star b))^2^(n+1)) := by
        rw [star_mul,mul_assoc,t.map_mul_pow,star_star]
        simp only [mul_assoc]
      calc t.norm (n+1) (a * b)^2^(n+1+1) = _ := (t.norm_pow _ _).trans e
        _ ≤ t.norm n ((star a * a) * (star (star b) * star b))^2^(n+1) := (le_abs_self _).trans (P _)
        _ ≤ (t.norm (n+1) (star a * a) * t.norm (n+1) (star (star b) * star b))^2^(n+1) :=
          pow_le_pow_left₀ (t.norm_nonneg _ _) (H _ _) _
        _ = (t.norm (n+1+1) a^2 * t.norm (n+1+1) (star b)^2)^2^(n+1) := by
          rw [t.norm_succ_sq,t.norm_succ_sq]
        _ = _ := by rw [t.norm_star,← mul_pow,← pow_mul,← pow_succ']
    · intro a
      calc |t.map (a^2^(n+1+1))| = |t.map ((a * a)^2^(n+1))| := by
            rw [← pow_two,← pow_mul,← pow_succ']
        _ ≤ t.norm n (a * a)^2^(n+1) := P _
        _ ≤ (t.norm (n+1) a * t.norm (n+1) a)^2^(n+1) := pow_le_pow_left₀ (t.norm_nonneg _ _) (H _ _) _
        _ = _ := by rw [← pow_two,← pow_mul,← pow_succ']

/-- **Hoelder's inequality.** -/
theorem norm_mul [StarModule ℝ A] (n : ℕ) (a b : A) :
    t.norm n (a * b) ≤ t.norm (n+1) a * t.norm (n+1) b := (t.mul_and_pow n).1 a b

theorem abs_map_pow_le [StarModule ℝ A] (n : ℕ) (a : A) :
    |t.map (a^2^(n+1))| ≤ t.norm n a ^ 2^(n+1) := (t.mul_and_pow n).2 a

theorem norm_mono_succ [StarModule ℝ A] (n : ℕ) (a : A) : t.norm n a ≤ t.norm (n+1) a := by
  simpa using t.norm_mul n a 1

theorem norm_mono [StarModule ℝ A] {m n : ℕ} (h : m ≤ n) (a : A) : t.norm m a ≤ t.norm n a :=
  monotone_nat_of_le_succ (fun k => t.norm_mono_succ k a) h

/-- **The triangle inequality.** -/
theorem norm_add [StarModule ℝ A] (n : ℕ) (a b : A) : t.norm n (a + b) ≤ t.norm n a + t.norm n b := by
  have s0 := add_nonneg (t.norm_nonneg n a) (t.norm_nonneg n b)
  induction n generalizing a b with
  | zero =>
    refine Real.sqrt_le_iff.mpr ⟨s0,?_⟩
    have e : star (a + b) * (a + b) = star a * a + star a * b + star b * a + star b * b := by
      rw [star_add,add_mul,mul_add,mul_add]
      abel
    rw [e]
    simp only [map_add,t.swap a b]
    nlinarith only [t.map_le a b,t.norm_zero_sq a,t.norm_zero_sq b]
  | succ n ih =>
    refine Real.sqrt_le_iff.mpr ⟨s0,?_⟩
    have tri (x y : A) : t.norm n (x + y) ≤ t.norm n x + t.norm n y :=
      ih x y (add_nonneg (t.norm_nonneg n x) (t.norm_nonneg n y))
    have e : star (a + b) * (a + b) = (star a * a + star b * b) + (star a * b + star b * a) := by
      rw [star_add,add_mul,mul_add,mul_add]
      abel
    have h1 := t.norm_mul n (star a) b
    have h2 := t.norm_mul n (star b) a
    rw [t.norm_star] at h1 h2
    rw [e]
    have k1 := tri (star a * a + star b * b) (star a * b + star b * a)
    have k2 := tri (star a * a) (star b * b)
    have k3 := tri (star a * b) (star b * a)
    nlinarith only [h1,h2,k1,k2,k3,t.norm_succ_sq n a,t.norm_succ_sq n b]

theorem norm_sub [StarModule ℝ A] (n : ℕ) (a b : A) : t.norm n (a - b) ≤ t.norm n a + t.norm n b := by
  simpa only [sub_eq_add_neg,t.norm_neg] using t.norm_add n a (-b)

theorem norm_sub_comm (n : ℕ) (a b : A) : t.norm n (a - b) = t.norm n (b - a) := by
  rw [← t.norm_neg,neg_sub]

theorem norm_sum [StarModule ℝ A] {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → A) :
    t.norm n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, t.norm n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (t.norm_add n _ _).trans (add_le_add le_rfl ih)

theorem norm_smul [StarModule ℝ A] (n : ℕ) (r : ℝ) (a : A) : t.norm n (r • a) = |r| * t.norm n a := by
  induction n generalizing r a with
  | zero =>
    have e : t.map (star (r • a) * (r • a)) = r^2 * t.map (star a * a) := by
      rw [star_smul,star_trivial,smul_mul_smul_comm,map_smul,smul_eq_mul,pow_two]
    simp only [norm]
    rw [e,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]
  | succ n ih =>
    simp only [norm]
    rw [star_smul,star_trivial,smul_mul_smul_comm,ih,abs_mul_self,← pow_two,
      Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]

/-! ## Contractions -/

/-- Multiplication by c from the left does not increase the norm of level 0. -/
def Contracts (c : A) : Prop := ∀ a, t.map (star (c * a) * (c * a)) ≤ t.map (star a * a)

namespace Contracts
variable {t} {c d : A}

theorem zero (h : t.Contracts c) (a : A) : t.norm 0 (c * a) ≤ t.norm 0 a := Real.sqrt_le_sqrt (h a)

theorem of_zero (h : ∀ a, t.norm 0 (c * a) ≤ t.norm 0 a) : t.Contracts c := fun a => by
  rw [← t.norm_zero_sq,← t.norm_zero_sq]
  exact pow_le_pow_left₀ (t.norm_nonneg _ _) (h a) 2

theorem star_mem [StarModule ℝ A] (h : t.Contracts c) : t.Contracts (star c) := of_zero fun a => by
  have e : star (star c * a) * (star c * a) = star a * (c * (star c * a)) := by
    rw [star_mul,star_star,mul_assoc]
  have k := t.map_le a (c * (star c * a))
  rw [← e,← t.norm_zero_sq] at k
  have z := t.norm_nonneg 0 (star c * a)
  have y := mul_le_mul_of_nonneg_left (h.zero (star c * a)) (t.norm_nonneg 0 a)
  rcases z.eq_or_lt with q | q
  · rw [← q]
    exact t.norm_nonneg 0 a
  · refine le_of_mul_le_mul_right ?_ q
    nlinarith only [k,y]

theorem mul (h : t.Contracts c) (k : t.Contracts d) : t.Contracts (c * d) := fun a => by
  rw [mul_assoc]
  exact (h _).trans (k a)

theorem isometry {u : A} (hu : star u * u = 1) : t.Contracts u := fun a => by
  rw [star_mul,mul_assoc,← mul_assoc (star u),hu,one_mul]

/-- Convex combinations of contractions are contractions. -/
theorem convex [StarModule ℝ A] (h : t.Contracts c) (k : t.Contracts d) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (rs : r + s ≤ 1) : t.Contracts (r • c + s • d) := of_zero fun a => by
  rw [add_mul,smul_mul_assoc,smul_mul_assoc]
  refine (t.norm_add 0 _ _).trans ?_
  rw [t.norm_smul,t.norm_smul,abs_of_nonneg hr,abs_of_nonneg hs]
  have x := mul_le_mul_of_nonneg_left (h.zero a) hr
  have y := mul_le_mul_of_nonneg_left (k.zero a) hs
  have z := mul_le_mul_of_nonneg_right rs (t.norm_nonneg 0 a)
  linarith only [x,y,z]

/-- A contraction from the left. -/
theorem left [StarModule ℝ A] (h : t.Contracts c) (n : ℕ) (a : A) : t.norm n (c * a) ≤ t.norm n a := by
  induction n generalizing c a with
  | zero => exact h.zero a
  | succ n ih =>
    refine norm_le_of_pow (n := n+1) (t.norm_nonneg _ _) ?_
    have e : t.map ((star (c * a) * (c * a))^2^(n+1)) =
        t.map (((star c * c) * (star (star a) * star a))^2^(n+1)) := by
      rw [star_mul,mul_assoc,t.map_mul_pow,star_star]
      simp only [mul_assoc]
    calc t.norm (n+1) (c * a)^2^(n+1+1) = _ := (t.norm_pow _ _).trans e
      _ ≤ t.norm n ((star c * c) * (star (star a) * star a))^2^(n+1) :=
        (le_abs_self _).trans (t.abs_map_pow_le _ _)
      _ ≤ t.norm n (star (star a) * star a)^2^(n+1) :=
        pow_le_pow_left₀ (t.norm_nonneg _ _) (ih (h.star_mem.mul h) _) _
      _ = _ := by rw [← t.norm_succ_sq,t.norm_star,← pow_mul,← pow_succ']

/-- A contraction from the right. -/
theorem right [StarModule ℝ A] (h : t.Contracts c) (n : ℕ) (a : A) : t.norm n (a * c) ≤ t.norm n a := by
  rw [← t.norm_star,star_mul]
  exact (h.star_mem.left n _).trans_eq (t.norm_star n a)

theorem norm_le [StarModule ℝ A] (h : t.Contracts c) (n : ℕ) : t.norm n c ≤ 1 := by
  simpa using h.left n 1

end Contracts

theorem norm_left {u : A} (hu : star u * u = 1) (n : ℕ) (a : A) : t.norm n (u * a) = t.norm n a := by
  have e : star (u * a) * (u * a) = star a * a := by
    rw [star_mul,mul_assoc,← mul_assoc (star u),hu,one_mul]
  cases n <;> simp only [norm,e]

theorem norm_right {u : A} (hu : u * star u = 1) (n : ℕ) (a : A) : t.norm n (a * u) = t.norm n a := by
  rw [← t.norm_star,star_mul,t.norm_left (by rwa [star_star]),t.norm_star]

/-! ## Two points -/

/-- **The inequality of Ball, Carlen and Lieb** for the exponent 2^(n+1). -/
theorem two_point [StarModule ℝ A] (n : ℕ) (a b : A) :
    t.norm n (a + b)^2 + t.norm n (a - b)^2 ≤
      2 * t.norm n a^2 + 2 * (2^(n+1) - 1) * t.norm n b^2 := by
  induction n generalizing a b with
  | zero =>
    have e : star (a + b) * (a + b) + star (a - b) * (a - b) = (2:ℝ) • (star a * a) + (2:ℝ) • (star b * b) := by
      rw [star_add,star_sub,two_smul,two_smul]
      noncomm_ring
    have f := congrArg t.map e
    simp only [map_add,map_smul,smul_eq_mul] at f
    rw [t.norm_zero_sq,t.norm_zero_sq,t.norm_zero_sq,t.norm_zero_sq,zero_add,pow_one]
    linarith only [f]
  | succ n ih =>
    set x := star a * a + star b * b with hx
    set y := star a * b + star b * a with hy
    have e1 : star (a + b) * (a + b) = x + y := by
      rw [star_add,add_mul,mul_add,mul_add,hx,hy]
      abel
    have e2 : star (a - b) * (a - b) = x - y := by
      rw [star_sub,sub_mul,mul_sub,mul_sub,hx,hy]
      abel
    rw [t.norm_succ_sq,t.norm_succ_sq,e1,e2]
    have h := ih x y
    have x1 : t.norm n x ≤ t.norm (n+1) a^2 + t.norm (n+1) b^2 := by
      rw [t.norm_succ_sq,t.norm_succ_sq]
      exact t.norm_add n _ _
    have y1 : t.norm n y ≤ 2 * (t.norm (n+1) a * t.norm (n+1) b) := by
      have h1 := t.norm_mul n (star a) b
      have h2 := t.norm_mul n (star b) a
      rw [t.norm_star] at h1 h2
      have h3 := t.norm_add n (star a * b) (star b * a)
      linarith only [h1,h2,h3]
    have p1 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
    have p2 : (2:ℝ)^(n+1+1) = 2 * 2^(n+1) := pow_succ' _ _
    rw [p2]
    generalize (2:ℝ)^(n+1) = P at *
    have f0 := t.norm_nonneg (n+1) a
    have h0 := t.norm_nonneg (n+1) b
    generalize t.norm (n+1) a = f at *
    generalize t.norm (n+1) b = k at *
    have x2 := pow_le_pow_left₀ (t.norm_nonneg n x) x1 2
    have y2 := pow_le_pow_left₀ (t.norm_nonneg n y) y1 2
    have y3 := mul_le_mul_of_nonneg_left y2 (by linarith only [p1] : 0 ≤ 2 * (P-1))
    refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (by positivity)
      (mul_nonneg (by linarith only [p1]) (by positivity))) ?_
    have q : (t.norm n (x + y) + t.norm n (x - y))^2 ≤
        4 * (f^2 + k^2)^2 + 4 * (P-1) * (2 * (f * k))^2 := by
      nlinarith only [sq_nonneg (t.norm n (x + y) - t.norm n (x - y)),h,x2,y3]
    have r : 0 ≤ ((2*P-1)^2 - 1) * (k^2)^2 := mul_nonneg (by nlinarith only [p1]) (sq_nonneg _)
    nlinarith only [q,r]

end Trace
end
end Theory.TraceNorm
