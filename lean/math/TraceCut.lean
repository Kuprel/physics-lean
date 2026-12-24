import math.TraceWalk

/-!
# Sums along an axis: general summands

The square root law holds with the norm of f in L^(4q) in the place of the operator norm, with a universal
constant. For the proof cut the singular values of f at the heights 2^i ‖f‖_(4q). The part with the singular
values of size 2^i has a very small L² norm, and its operator norm is at most 2^i ‖f‖_(4q).
-/

set_option autoImplicit false

namespace Theory.TraceCut
open Complex NormedSpace Theory.TraceNorm Theory.TraceState Theory.TraceWalk
open scoped CStarAlgebra
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-! ## Interpolation between the levels 0, n and n+1 -/

theorem norm_pow_two (t : Trace A) (j i : ℕ) (b : A) (h : star b = b) :
    t.norm j (b^2^i) = t.norm (j+i) b ^ 2^i := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have e : b^2^(i+1) = star (b^2^i) * b^2^i := by rw [star_pow,h,← pow_two,← pow_mul,← pow_succ]
    rw [e,← t.norm_succ_sq,ih,← pow_mul,← pow_succ,Nat.add_right_comm,Nat.add_assoc]

/-- Hoelder's inequality for the product of a, b, b², b⁴, … with b = a* a. -/
theorem norm_chain (t : Trace A) (n j : ℕ) (a : A) :
    t.norm j (a * (star a * a)^(2^n-1)) ≤ t.norm (j+n+1) a ^ (2^(n+1)-1) := by
  induction n generalizing j with
  | zero => simpa using t.norm_mono_succ j a
  | succ n ih =>
    have p : 1 ≤ 2^n := Nat.one_le_two_pow
    have e : 2^(n+1) - 1 = (2^n - 1) + 2^n := by omega
    have e2 : 2^(n+1+1) - 1 = (2^(n+1) - 1) + 2^(n+1) := by omega
    have h : star (star a * a) = star a * a := by rw [star_mul,star_star]
    rw [e2,pow_add _ (2^(n+1)-1),e,pow_add _ (2^n-1),← mul_assoc,← e]
    refine (t.norm_mul j _ _).trans ?_
    have k := ih (j+1)
    rw [norm_pow_two t _ _ _ h,← t.norm_succ_sq,← pow_mul,← pow_succ']
    have f : j + 1 + n + 1 = j + (n+1) + 1 := by omega
    rw [f] at k ⊢
    exact mul_le_mul_of_nonneg_right k (pow_nonneg (t.norm_nonneg _ _) _)

theorem interpolate (t : Trace A) (n : ℕ) (a : A) :
    t.norm n a ^ 2^(n+1) ≤ t.norm 0 a * t.norm (n+1) a ^ (2^(n+1)-1) := by
  have p : 2^n = (2^n-1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have e : (star a * a)^2^n = star a * (a * (star a * a)^(2^n-1)) := by
    conv_lhs => rw [p,pow_succ',mul_assoc]
  rw [t.norm_pow,e]
  refine (t.map_le _ _).trans ?_
  have k := norm_chain t n 0 a
  rw [zero_add] at k
  exact mul_le_mul_of_nonneg_left k (t.norm_nonneg _ _)

/-! ## The mean square -/

/-- The product of the first T translates of u. -/
def line (σ : A →⋆ₐ[ℂ] A) (u : A) : ℕ → A
  | 0 => 1
  | T+1 => u * σ (line σ u T)

theorem iterate_star (σ : A →⋆ₐ[ℂ] A) (n : ℕ) (a : A) : σ^[n] (star a) = star (σ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_star]

theorem line_succ (σ : A →⋆ₐ[ℂ] A) (u : A) (n : ℕ) : line σ u (n+1) = line σ u n * σ^[n] u := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    conv_lhs => rw [line,ih,map_mul,← mul_assoc,← Function.iterate_succ_apply' σ]
    rfl

theorem walk_add (σ : A →⋆ₐ[ℂ] A) (u f : A) (m n : ℕ) :
    walk σ u u f (m+n) = walk σ u u f m + line σ u m * σ^[m] (walk σ u u f n) * star (line σ u m) := by
  induction m with
  | zero => simp [line,walk]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [walk,line,ih,map_add,map_mul,map_star,star_mul,mul_add,add_mul,Function.iterate_succ_apply',
      mul_assoc,add_assoc]

theorem line_unitary (σ : A →⋆ₐ[ℂ] A) {u : A} (h : star u * u = 1) (h' : u * star u = 1) (n : ℕ) :
    star (line σ u n) * line σ u n = 1 ∧ line σ u n * star (line σ u n) = 1 := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    simp only [line,star_mul]
    constructor
    · rw [mul_assoc,← mul_assoc (star u),h,one_mul,← map_star,← map_mul,ih.1,map_one]
    · rw [mul_assoc,← mul_assoc (σ _),← map_star,← map_mul,ih.2,map_one,one_mul,h']

theorem fold (s : State A) (m : Mirror s) (a : A) : m.σ (m.θ (m.σ a)) = m.θ a := by
  have h := m.σθ (m.θ a)
  rwa [m.θθ] at h

theorem fold_line {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (n : ℕ) :
    m.σ^[n] (m.θ (line m.σ u n)) = star (line m.σ u n) := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [Function.iterate_succ_apply,line_succ,← line_succ]
    conv_lhs => rw [line,map_mul,map_mul,fold,o.ru,iterate_map_mul,ih,iterate_star]
    rw [line_succ,star_mul]

theorem fold_walk {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (n : ℕ) :
    m.σ^[n] (m.θ (walk m.σ u u f n)) = -(star (line m.σ u n) * walk m.σ u u f n * line m.σ u n) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have e : m.σ (m.θ (walk m.σ u u f (n+1))) =
        -(star u * f * u) + star u * m.θ (walk m.σ u u f n) * u := by
      simp only [walk,map_add,map_mul,map_star,fold,o.ru,o.rh,star_star]
    have w : walk m.σ u u f 1 = f := by simp [walk]
    have p := (line_unitary m.σ o.uu o.uu' n).1
    rw [Function.iterate_succ_apply,e,iterate_map_add,iterate_map_neg]
    simp only [iterate_map_mul,ih,iterate_star]
    rw [walk_add,w,line_succ,star_mul]
    generalize line m.σ u n = P at *
    generalize walk m.σ u u f n = S
    generalize m.σ^[n] u = v
    generalize m.σ^[n] f = g
    have q : star v * star P * (P * g * star P) * (P * v) =
        star v * (star P * P) * g * (star P * P) * v := by noncomm_ring
    rw [mul_add,add_mul,q,p]
    noncomm_ring

theorem norm_iterate {s : State A} (m : Mirror s) (n k : ℕ) (a : A) :
    s.trace.norm k (m.σ^[n] a) = s.trace.norm k a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',norm_star_hom s m.σ_map,ih]

theorem walk_mem {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (n : ℕ) :
    walk m.σ u u f n ∈ m.half := by
  induction n with
  | zero => exact zero_mem _
  | succ n ih => exact add_mem o.hh (mul_mem (mul_mem o.hu (m.up _ ih)) (star_mem o.hu))

/-- Reflection positivity: the difference of F and its mirror image. -/
theorem double {s : State A} (m : Mirror s) {a : A} (h : a ∈ m.half) :
    s.trace.norm 0 (a - m.θ a) ≤ √2 * s.trace.norm 0 a := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (s.trace.norm_nonneg _ _)) ?_
  have e : star (a - m.θ a) * (a - m.θ a) =
      star a * a - star a * m.θ a - star (m.θ a) * a + star (m.θ a) * m.θ a := by
    rw [star_sub]
    noncomm_ring
  have t : s.trace.norm 0 (m.θ a) = s.trace.norm 0 a := norm_star_hom s m.θ_map 0 a
  have p : 0 ≤ s.trace.map (star (m.θ a) * a) := m.pos a h
  rw [mul_pow,Real.sq_sqrt zero_le_two,s.trace.norm_zero_sq,e,map_add,map_sub,map_sub,s.trace.swap (m.θ a) a,
    ← s.trace.norm_zero_sq,← s.trace.norm_zero_sq,t]
  linarith only [p]

theorem walk_double {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (n : ℕ) :
    s.trace.norm 0 (walk m.σ u u f (n+n)) ≤ √2 * s.trace.norm 0 (walk m.σ u u f n) := by
  have k := double m (walk_mem m o n)
  rw [← norm_iterate m n,iterate_map_sub,fold_walk m o] at k
  obtain ⟨p,p'⟩ := line_unitary m.σ o.uu o.uu' n
  rw [walk_add]
  generalize line m.σ u n = P at *
  generalize walk m.σ u u f n = S at *
  have e : S + P * m.σ^[n] S * star P = P * (m.σ^[n] S - -(star P * S * P)) * star P := by
    have q : P * (m.σ^[n] S - -(star P * S * P)) * star P =
      (P * star P) * S * (P * star P) + P * m.σ^[n] S * star P := by noncomm_ring
    rw [q,p',one_mul,mul_one]
  rw [e,s.trace.norm_right (by rwa [star_star]),s.trace.norm_left p]
  exact k

/-- The square root law for the mean square. -/
theorem walk_mean {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (T : ℕ) (hT : 1 ≤ T) :
    s.trace.norm 0 (walk m.σ u u f T) ≤ (4 * √T - 3) * s.trace.norm 0 f := by
  have f0 := s.trace.norm_nonneg 0 f
  have w : walk m.σ u u f 1 = f := by simp [walk]
  have r0 := Real.sqrt_nonneg 2
  have r1 : 7/5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    rcases Nat.even_or_odd' T with ⟨n,h | h⟩
    · have k := (walk_double m o n).trans (mul_le_mul_of_nonneg_left (ih n (by omega) (by omega)) r0)
      have e : √(T:ℝ) = √2 * √n := by rw [h,Nat.cast_mul,Real.sqrt_mul (by simp),Nat.cast_ofNat]
      rw [e]
      rw [← two_mul,← h] at k
      nlinarith only [k,f0,mul_le_mul_of_nonneg_right r1 f0]
    · rcases Nat.eq_zero_or_pos n with n0 | n0
      · have e : T = 1 := by omega
        rw [e,w]
        norm_num
      · have k := (walk_double m o n).trans (mul_le_mul_of_nonneg_left (ih n (by omega) n0) r0)
        have e : √2 * √(n:ℝ) ≤ √T := by
          rw [← Real.sqrt_mul zero_le_two]
          refine Real.sqrt_le_sqrt ?_
          rw [h]
          push_cast
          linarith only
        have g : s.trace.norm 0 (walk m.σ u u f T) ≤
            s.trace.norm 0 f + s.trace.norm 0 (walk m.σ u u f (n+n)) := by
          rw [h,two_mul,walk]
          refine (s.trace.norm_add 0 _ _).trans (add_le_add le_rfl (le_of_eq ?_))
          rw [s.trace.norm_right (by rw [star_star,o.uu]),s.trace.norm_left o.uu,norm_star_hom s m.σ_map]
        nlinarith only [k,g,f0,mul_le_mul_of_nonneg_right r1 f0,mul_le_mul_of_nonneg_right e f0]

theorem walk_mean' {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (T : ℕ) :
    s.trace.norm 0 (walk m.σ u u f T) ≤ 4 * √T * s.trace.norm 0 f := by
  rcases Nat.eq_zero_or_pos T with h | h
  · simp [h,walk]
  · nlinarith only [walk_mean m o T h,s.trace.norm_nonneg 0 f]

/-! ## Cutting -/

theorem walk_sub (σ : A →⋆ₐ[ℂ] A) (u f g : A) (T : ℕ) :
    walk σ u u (f - g) T = walk σ u u f T - walk σ u u g T := by
  induction T with
  | zero => simp [walk]
  | succ T ih =>
    simp only [walk,ih,map_sub]
    noncomm_ring

/-- Odd functions of a self-adjoint odd element are odd. -/
theorem odd_cfc {s : State A} {m : Mirror s} {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f) {g : ℝ → ℝ}
    (c : Continuous g) (h : ∀ x, g (-x) = -g x) : m.Odd u (cfc g f) where
  hu := o.hu
  uu := o.uu
  uu' := o.uu'
  ru := o.ru
  hh := by
    have := m.closed
    exact cfc_mem (𝕜' := ℂ) g o.hh
  rh := by
    -- the automorphism x ↦ u σθ(x) u* maps f to -f
    let U : unitary A := ⟨u,Unitary.mem_iff.mpr ⟨o.uu,o.uu'⟩⟩
    let φ : A →⋆ₐ[ℂ] A := ((Unitary.conjStarAlgAut ℂ A U : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A).comp (m.σ.comp m.θ)
    have e (x : A) : φ x = u * m.σ (m.θ x) * star u := rfl
    have back (x : A) : m.σ (m.θ x) = star u * φ x * u := by
      have q : star u * φ x * u = (star u * u) * m.σ (m.θ x) * (star u * u) := by
        rw [e]
        noncomm_ring
      rw [q,o.uu,one_mul,mul_one]
    have ef : φ f = -f := by
      have q : u * -(star u * f * u) * star u = -((u * star u) * f * (u * star u)) := by noncomm_ring
      rw [e,o.rh,q,o.uu',one_mul,mul_one]
    have k : φ (cfc g f) = cfc g (φ f) :=
      StarAlgHom.map_cfc φ g f c.continuousOn (map_continuous φ) sa (by rw [ef]; exact sa.neg)
    have l : cfc g (-f) = -cfc g f := by
      rw [← cfc_comp_neg g f c.continuousOn sa,← cfc_neg]
      exact congrArg (fun k => cfc k f) (funext h)
    rw [back,k,ef,l]
    noncomm_ring

theorem trace_cfc_le (s : State A) (f : A) {g h : ℝ → ℝ} (cg : Continuous g) (ch : Continuous h)
    (l : ∀ x, g x ≤ h x) : s.trace.map (cfc g f) ≤ s.trace.map (cfc h f) := by
  have cr : Continuous (fun x => √(h x - g x)) := (ch.sub cg).sqrt
  have p := s.trace.pos (cfc (fun x => √(h x - g x)) f)
  have e : star (cfc (fun x => √(h x - g x)) f) * cfc (fun x => √(h x - g x)) f = cfc h f - cfc g f := by
    rw [(IsSelfAdjoint.cfc (f := fun x => √(h x - g x)) (a := f)).star_eq,
      ← cfc_mul _ _ f cr.continuousOn cr.continuousOn,← cfc_sub _ _ f ch.continuousOn cg.continuousOn]
    congr 1
    funext x
    exact Real.mul_self_sqrt (sub_nonneg.mpr (l x))
  rw [e,map_sub] at p
  linarith only [p]

/-- Markov's inequality: the mean square of a function of f which vanishes for the small eigenvalues. -/
theorem tail (s : State A) {f : A} (sa : IsSelfAdjoint f) {g : ℝ → ℝ} (c : Continuous g) {y : ℝ} (hy : 0 ≤ y)
    (small : ∀ x, |g x| ≤ |x|) (zero : ∀ x, |x| ≤ y → g x = 0) (n : ℕ) :
    s.trace.norm 0 (cfc g f) * y^(2^n-1) ≤ s.trace.norm n f ^ 2^n := by
  have p : 2^n = (2^n-1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  refine le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg (s.trace.norm_nonneg _ _) _) ?_
  have c2 : Continuous (fun x => g x * g x) := c.mul c
  have e1 : (s.trace.norm 0 (cfc g f) * y^(2^n-1))^2 =
      s.trace.map (cfc (fun x => (y^(2^n-1))^2 * (g x * g x)) f) := by
    rw [cfc_const_mul _ _ f c2.continuousOn,cfc_mul g g f c.continuousOn c.continuousOn,map_smul,smul_eq_mul,
      mul_pow,s.trace.norm_zero_sq,(IsSelfAdjoint.cfc (f := g) (a := f)).star_eq,mul_comm]
  have e2 : (s.trace.norm n f ^ 2^n)^2 = s.trace.map (cfc (fun x : ℝ => x^(2 * 2^n)) f) := by
    rw [← pow_mul,← pow_succ,s.trace.norm_pow,sa.star_eq,← pow_two,← pow_mul,cfc_pow_id (R := ℝ) f _ sa]
  rw [e1,e2]
  refine trace_cfc_le s f (continuous_const.mul c2) (continuous_pow _) fun x => ?_
  have x2 : 0 ≤ x^(2 * 2^n) := by rw [pow_mul]; positivity
  rcases le_total |x| y with h | h
  · rw [zero x h]
    simpa using x2
  · have k : y^(2^n-1) * |g x| ≤ |x|^2^n := by
      conv_rhs => rw [p,pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hy h _) (small x) (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
    have q := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy _) (abs_nonneg _)) k 2
    rw [mul_pow,sq_abs,← pow_mul |x|,mul_comm (2^n) 2,pow_mul |x|,sq_abs,← pow_mul] at q
    rwa [← pow_two (g x),← pow_mul,pow_mul x]

/-- Cut off at the height l. -/
def clamp (l x : ℝ) : ℝ := max (-l) (min l x)

theorem clamp_cont (l : ℝ) : Continuous (clamp l) := continuous_const.max (continuous_const.min continuous_id)

theorem clamp_neg {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : clamp l (-x) = -clamp l x := by
  unfold clamp
  rcases max_cases (-l) (min l (-x)) with h | h <;> rcases max_cases (-l) (min l x) with k | k <;>
    rcases min_cases l (-x) with p | p <;> rcases min_cases l x with q | q <;> linarith

theorem clamp_abs {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : |clamp l x| ≤ l :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hl]) (min_le_left _ _)⟩

theorem clamp_eq {l x : ℝ} (h : |x| ≤ l) : clamp l x = x := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [clamp,min_eq_right b,max_eq_right a]

theorem clamp_step {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    |clamp (2*l) x - clamp l x| ≤ l ∧ |clamp (2*l) x - clamp l x| ≤ |x| := by
  unfold clamp
  rw [abs_le,abs_le]
  rcases abs_cases x with r | r <;>
    rcases max_cases (-(2*l)) (min (2*l) x) with h | h <;> rcases max_cases (-l) (min l x) with k | k <;>
    rcases min_cases (2*l) x with p | p <;> rcases min_cases l x with q | q <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- One piece: the bounded function g has the size xδ, and its mean square is very small. -/
theorem piece {s : State A} (m : Mirror s) {u g : A} (o : m.Odd u g) (sa : IsSelfAdjoint g) {δ x : ℝ}
    (hδ : 0 ≤ δ) (hx : 0 < x) (n T : ℕ) (big : ‖g‖ ≤ x * δ)
    (small : s.trace.norm 0 g * x^(2^(n+2)-1) ≤ δ) :
    s.trace.norm n (walk m.σ u u g T) * x ≤ 120 * √(2^(n+2) * T) * δ := by
  set K := 120 * √(2^(n+2) * T) * δ with hK
  have K0 : 0 ≤ K := by positivity
  have r : √(T:ℝ) ≤ √(2^(n+2) * T) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg T) (one_le_pow₀ one_le_two))
  have b := Mirror.walk_bounded m o sa big (n+1) T
  have b' : s.trace.norm (n+1) (walk m.σ u u g T) ≤ K * x := b.trans_eq (by rw [hK]; ring)
  have a := walk_mean' m o T
  have i := interpolate s.trace n (walk m.σ u u g T)
  have N0 := s.trace.norm_nonneg (n+1) (walk m.σ u u g T)
  have G0 := s.trace.norm_nonneg 0 g
  generalize walk m.σ u u g T = S at *
  have p : 2^(n+1) = (2^(n+1)-1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have p2 : 2^(n+2) - 1 = (2^(n+1)-1) + 2^(n+1) := by
    have : 2^(n+2) = 2 * 2^(n+1) := pow_succ' 2 (n+1)
    omega
  refine Trace.norm_le_of_pow (n := n) K0 ?_
  have x1 : 0 ≤ x^(2^(n+1)-1) := pow_nonneg hx.le _
  have x2 : 0 ≤ x^2^(n+1) := pow_nonneg hx.le _
  have K1 : 0 ≤ K^(2^(n+1)-1) := pow_nonneg K0 _
  calc (s.trace.norm n S * x)^2^(n+1) = s.trace.norm n S ^ 2^(n+1) * x^2^(n+1) := mul_pow _ _ _
    _ ≤ (4 * √T * s.trace.norm 0 g) * (K * x)^(2^(n+1)-1) * x^2^(n+1) := by
      refine mul_le_mul_of_nonneg_right (i.trans ?_) x2
      exact mul_le_mul a (pow_le_pow_left₀ N0 b' _) (pow_nonneg N0 _) (by positivity)
    _ = K^(2^(n+1)-1) * (4 * √T * (s.trace.norm 0 g * x^(2^(n+2)-1))) := by
      rw [p2,pow_add,mul_pow]
      ring
    _ ≤ K^(2^(n+1)-1) * K := by
      refine mul_le_mul_of_nonneg_left ?_ K1
      calc 4 * √T * (s.trace.norm 0 g * x^(2^(n+2)-1)) ≤ 4 * √T * δ :=
            mul_le_mul_of_nonneg_left small (by positivity)
        _ ≤ K := mul_le_mul_of_nonneg_right (by linarith only [r,Real.sqrt_nonneg (T:ℝ)]) hδ
    _ = K^2^(n+1) := by
      conv_rhs => rw [p,pow_succ]

/-- The sum of the pieces up to the height 2^M δ. -/
theorem pieces {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f) {δ : ℝ}
    (hδ : 0 < δ) (n T : ℕ) (h : s.trace.norm (n+2) f ≤ δ) (M : ℕ) :
    s.trace.norm n (walk m.σ u u (cfc (clamp (2^M * δ)) f) T) ≤
      120 * √(2^(n+1) * T) * δ + (2 - 2 * (1/2)^M) * (120 * √(2^(n+2) * T) * δ) := by
  induction M with
  | zero =>
    have b : ‖cfc (clamp δ) f‖ ≤ δ := norm_cfc_le hδ.le fun x _ => clamp_abs hδ.le x
    have k := Mirror.walk_bounded m (odd_cfc o sa (clamp_cont δ) (clamp_neg hδ.le)) IsSelfAdjoint.cfc b n T
    simpa using k
  | succ M ih =>
    set l := 2^M * δ with hl
    have l0 : 0 < l := by positivity
    have e : (2:ℝ)^(M+1) * δ = 2 * l := by rw [hl]; ring
    let g : ℝ → ℝ := fun x => clamp (2*l) x - clamp l x
    have cg : Continuous g := (clamp_cont _).sub (clamp_cont _)
    have og : m.Odd u (cfc g f) := odd_cfc o sa cg fun x => by
      simp only [g]
      rw [clamp_neg (by positivity),clamp_neg l0.le]
      ring
    have eg : cfc g f = cfc (clamp (2*l)) f - cfc (clamp l) f :=
      cfc_sub _ _ f (clamp_cont _).continuousOn (clamp_cont _).continuousOn
    have big : ‖cfc g f‖ ≤ 2^M * δ := norm_cfc_le l0.le fun x _ => (clamp_step l0.le x).1
    have t := tail s sa cg l0.le (fun x => (clamp_step l0.le x).2) (fun x hx => by
      simp only [g]
      rw [clamp_eq hx,clamp_eq (by linarith only [hx,l0]),sub_self]) (n+2)
    have small : s.trace.norm 0 (cfc g f) * (2^M)^(2^(n+2)-1) ≤ δ := by
      have p : 2^(n+2) = (2^(n+2)-1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      have t' := t.trans (pow_le_pow_left₀ (s.trace.norm_nonneg _ _) h _)
      have q : δ^2^(n+2) = δ * δ^(2^(n+2)-1) := by
        conv_lhs => rw [p,pow_succ']
      rw [hl,mul_pow,← mul_assoc,q] at t'
      exact le_of_mul_le_mul_right t' (pow_pos hδ _)
    have k := piece m og IsSelfAdjoint.cfc hδ.le (by positivity : (0:ℝ) < 2^M) n T big small
    have k' : s.trace.norm n (walk m.σ u u (cfc g f) T) ≤ (1/2)^M * (120 * √(2^(n+2) * T) * δ) := by
      rw [one_div,inv_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    have d : walk m.σ u u (cfc (clamp (2*l)) f) T =
        walk m.σ u u (cfc (clamp l) f) T + walk m.σ u u (cfc g f) T := by
      rw [eg,walk_sub]
      abel
    rw [e,d]
    refine (s.trace.norm_add n _ _).trans ((add_le_add ih k').trans_eq ?_)
    rw [pow_succ]
    ring

theorem walk_bound_pos {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f) {δ : ℝ}
    (hδ : 0 < δ) (n T : ℕ) (h : s.trace.norm (n+2) f ≤ δ) :
    s.trace.norm n (walk m.σ u u f T) ≤ 480 * √(2^(n+1) * T) * δ := by
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (‖f‖ / δ) (one_lt_two (α := ℝ))
  have b : ‖f‖ ≤ 2^M * δ := ((div_lt_iff₀ hδ).mp hM).le
  have e : cfc (clamp (2^M * δ)) f = f := by
    have q : cfc (clamp (2^M * δ)) f = cfc (id : ℝ → ℝ) f := cfc_congr fun x hx => by
      refine clamp_eq (le_trans ?_ b)
      have k := norm_apply_le_norm_cfc (𝕜 := ℝ) id f hx continuousOn_id sa
      rwa [cfc_id ℝ f sa] at k
    rw [q,cfc_id ℝ f sa]
  have k := pieces m o sa hδ n T h M
  rw [e] at k
  have r : √((2:ℝ)^(n+2) * T) ≤ 3/2 * √(2^(n+1) * T) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_succ _ (n+1)]
    have : (0:ℝ) ≤ 2^(n+1) * T := by positivity
    linarith only [this]
  have r' := mul_le_mul_of_nonneg_right r hδ.le
  have q0 : 0 ≤ (1/2:ℝ)^M * (120 * √(2^(n+2) * T) * δ) := by positivity
  linarith only [k,r',q0]

/-- The square root law for self-adjoint summands. -/
theorem walk_bound_real {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (sa : IsSelfAdjoint f)
    (n T : ℕ) :
    s.trace.norm n (walk m.σ u u f T) ≤ 480 * √(2^(n+1) * T) * s.trace.norm (n+2) f := by
  have N := s.trace.norm_nonneg (n+2) f
  have C : 0 ≤ 480 * √((2:ℝ)^(n+1) * T) := by positivity
  have k (δ : ℝ) (hδ : 0 < δ) := walk_bound_pos m o sa (add_pos_of_nonneg_of_pos N hδ) n T
    (le_add_of_nonneg_right hδ.le)
  generalize 480 * √((2:ℝ)^(n+1) * T) = c at *
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have q := k (ε/(c+1)) (by positivity)
  have w : c * (ε/(c+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hε]
  linarith only [q,w]

/-! ## Real and imaginary part -/

theorem walk_add_left (σ : A →⋆ₐ[ℂ] A) (u f g : A) (T : ℕ) :
    walk σ u u (f + g) T = walk σ u u f T + walk σ u u g T := by
  induction T with
  | zero => simp [walk]
  | succ T ih =>
    simp only [walk,ih,map_add]
    noncomm_ring

theorem walk_smul (σ : A →⋆ₐ[ℂ] A) (u : A) (c : ℂ) (f : A) (T : ℕ) :
    walk σ u u (c • f) T = c • walk σ u u f T := by
  induction T with
  | zero => simp [walk]
  | succ T ih => simp only [walk,ih,map_smul,smul_add,mul_smul_comm,smul_mul_assoc]

/-- A complex factor of modulus r. -/
theorem norm_smul_complex (s : State A) (n : ℕ) (c : ℂ) (a : A) :
    s.trace.norm n (c • a) = ‖c‖ * s.trace.norm n a := by
  have one : s.trace.norm n (cexp (arg c * I) • a) = s.trace.norm n a := by
    have h : star (cexp (arg c * I) • (1:A)) * (cexp (arg c * I) • (1:A)) = 1 := by
      rw [star_smul,smul_mul_smul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
      simp
    rw [← s.trace.norm_left h n a,smul_mul_assoc,one_mul]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [mul_smul,Complex.coe_smul,s.trace.norm_smul,one,abs_of_nonneg (norm_nonneg c)]

theorem odd_star {s : State A} {m : Mirror s} {u f : A} (o : m.Odd u f) : m.Odd u (star f) where
  hu := o.hu
  uu := o.uu
  uu' := o.uu'
  ru := o.ru
  hh := star_mem o.hh
  rh := by
    rw [map_star,map_star,o.rh]
    simp only [star_neg,star_mul,star_star,mul_assoc]

theorem odd_add {s : State A} {m : Mirror s} {u f g : A} (o : m.Odd u f) (o' : m.Odd u g) :
    m.Odd u (f + g) where
  hu := o.hu
  uu := o.uu
  uu' := o.uu'
  ru := o.ru
  hh := add_mem o.hh o'.hh
  rh := by
    rw [map_add,map_add,o.rh,o'.rh]
    noncomm_ring

theorem odd_smul {s : State A} {m : Mirror s} {u f : A} (o : m.Odd u f) (c : ℂ) : m.Odd u (c • f) where
  hu := o.hu
  uu := o.uu
  uu' := o.uu'
  ru := o.ru
  hh := m.half.smul_mem o.hh c
  rh := by rw [map_smul,map_smul,o.rh,mul_smul_comm,smul_mul_assoc,smul_neg]

/-- **The square root law** with the constant 960. -/
theorem walk_bound_sharp {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f) (n T : ℕ) :
    s.trace.norm n (walk m.σ u u f T) ≤ 960 * √(2^(n+1) * T) * s.trace.norm (n+2) f := by
  set a := (1/2:ℂ) • (f + star f) with ha
  set b := (-I/2:ℂ) • (f + (-1:ℂ) • star f) with hb
  have oa : m.Odd u a := odd_smul (odd_add o (odd_star o)) _
  have ob : m.Odd u b := odd_smul (odd_add o (odd_smul (odd_star o) _)) _
  have sa : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff,ha,star_smul,star_add,star_star,add_comm (star f)]
    simp
  have sb : IsSelfAdjoint b := by
    rw [isSelfAdjoint_iff,hb,star_smul,star_add,star_smul,star_star]
    simp only [Complex.star_def,map_div₀,map_neg,map_one,Complex.conj_I,map_ofNat]
    module
  have N := s.trace.norm_nonneg (n+2) f
  have na : s.trace.norm (n+2) a ≤ s.trace.norm (n+2) f := by
    have t := s.trace.norm_add (n+2) f (star f)
    rw [s.trace.norm_star] at t
    rw [ha,norm_smul_complex]
    norm_num
    linarith only [t]
  have nb : s.trace.norm (n+2) b ≤ s.trace.norm (n+2) f := by
    have t := s.trace.norm_add (n+2) f ((-1:ℂ) • star f)
    rw [norm_smul_complex,s.trace.norm_star,_root_.norm_neg,NormOneClass.norm_one,one_mul] at t
    rw [hb,norm_smul_complex,norm_div,_root_.norm_neg,Complex.norm_I,Complex.norm_ofNat]
    linarith only [t]
  have e : f = a + I • b := by
    have i : I * (-I/2) = 1/2 := by
      rw [mul_div_assoc',mul_neg,Complex.I_mul_I,neg_neg]
    rw [ha,hb,smul_smul,i]
    module
  clear_value a b
  have w : walk m.σ u u f T = walk m.σ u u a T + I • walk m.σ u u b T := by
    conv_lhs => rw [e]
    rw [walk_add_left,walk_smul]
  have C : 0 ≤ 480 * √((2:ℝ)^(n+1) * T) := by positivity
  have ka := (walk_bound_real m oa sa n T).trans (mul_le_mul_of_nonneg_left na C)
  have kb := (walk_bound_real m ob sb n T).trans (mul_le_mul_of_nonneg_left nb C)
  rw [w]
  refine (s.trace.norm_add n _ _).trans ?_
  rw [norm_smul_complex,Complex.norm_I,one_mul]
  linarith only [ka,kb]

/-- **The square root law.** Let f be an odd element, that is, the reflection of the first step maps f to
-u* f u. The sum of T translates of f, carried back along the axis with u, has the norm at most
6000 √(qT) ‖f‖_(4q) in L^q. Here q = 2^(n+1), and the constant depends on nothing. -/
theorem _root_.Theory.TraceState.Mirror.walk_bound {s : State A} (m : Mirror s) {u f : A} (o : m.Odd u f)
    (n T : ℕ) :
    s.trace.norm n (walk m.σ u u f T) ≤ 6000 * √(2^(n+1) * T) * s.trace.norm (n+2) f := by
  refine (walk_bound_sharp m o n T).trans (mul_le_mul_of_nonneg_right ?_ (s.trace.norm_nonneg _ _))
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end
end Theory.TraceCut
