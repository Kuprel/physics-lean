import math.WilsonScaleStep

/-!
# Induction over scales with one logarithm

Let ℓ(R,T) be the loss of the normalized R × T Wilson loop and let l be N/β, as in
`math.WilsonScaleStep`. The hypothesis `split` of this file compares the loss at the scale T with
the loss at a smaller scale w = 2^J. The square root on the right contains the square of the loss
at the scale w with the coefficient 1, and the cost of one step in time is added to this square. So
the costs of the scales add up in ℓ itself and not in its square root. This needs averages over
paths in a plane only, so it holds in all dimensions d ≥ 3.

The result is ℓ(R,T) ≤ C l R (1 + log T) for T ≤ R and 8 l R ≤ 1, with an absolute constant C
(`loss`).
-/

set_option autoImplicit false

namespace Theory.WilsonScaleLog
open Real Finset
noncomputable section

/-- The terms of the ends of the paths at the scale 2^J. -/
def tips (f : ℕ → ℕ → ℝ) (J : ℕ) : ℝ :=
  √(f (2^J) (2^J)) + ∑ j ∈ Ico 1 J, √(f (2^(j+1)) (2^j))

/-- The facts about the loss that enter the induction. -/
structure Planar (l : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  pos : 0 ≤ l
  left : ∀ T, Monotone fun R => f R T
  right : ∀ R, Monotone (f R)
  linear : ∀ R T, f R T ≤ T * f R 1
  one : ∀ R : ℕ, 4 * l * R ≤ 1 → f R 1 ≤ exp 1 * l * R
  split : ∀ J R T : ℕ, 4 * 2^J ≤ R → T ≤ R → 4 * l * R ≤ 1 →
    √(f R T) ≤ √((√(f R (2^J)) + 4 * tips f J)^2 + exp 1 * l * T * (R/2^J + 4*J)) +
      2 * √(f T (2^J)) + 3 * tips f J

/-- The bound at the scale 2^J. -/
def Good (l : ℝ) (f : ℕ → ℕ → ℝ) (J : ℕ) : Prop :=
  ∀ R : ℕ, 2^J ≤ R → 4 * l * R ≤ 1 → √(f R (2^J)) ≤ 2400 * √(1+J) * (√l * √R)

variable {l : ℝ} {f : ℕ → ℕ → ℝ}

theorem root_shift {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √((√a + b)^2 + (c + d)) ≤ √(a+c) + b + √d := by
  rw [sqrt_le_left (by positivity)]
  have a1 := sq_sqrt ha
  have a2 := sq_sqrt (add_nonneg ha hc)
  have a3 := sq_sqrt hd
  have m := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (show a ≤ a+c by linarith only [hc])) hb
  have n : 0 ≤ (√(a+c)+b)*√d := by positivity
  linarith only [a1,a2,a3,m,n]

theorem root_plus {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) : √(x^2 + c) ≤ x + √c := by
  rw [sqrt_le_left (by positivity)]
  have a := sq_sqrt hc
  have n : 0 ≤ x*√c := by positivity
  linarith only [a,n]

theorem two_pow (k : ℕ) : ((2^k : ℕ) : ℝ) = 2^k := by push_cast; ring

theorem tips_nonneg (J : ℕ) : 0 ≤ tips f J :=
  add_nonneg (sqrt_nonneg _) (sum_nonneg fun _ _ => sqrt_nonneg _)

theorem tips_le {K : ℕ} {m : ℝ} (hl : 0 ≤ l) (hm : 2400 * √(1+K) ≤ m) (g : ∀ j ≤ K, Good l f j)
    (s : 4 * l * (2:ℝ)^K ≤ 1) : tips f K ≤ 9/2 * m * (√l * √((2:ℝ)^K)) := by
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  have a := g K le_rfl (2^K) le_rfl (by rwa [two_pow])
  rw [two_pow] at a
  have a' := a.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have b : ∑ j ∈ Ico 1 K, √(f (2^(j+1)) (2^j)) ≤ m * √l * (7/2 * √((2:ℝ)^K)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (WilsonScaleStep.roots K) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mem_Ico] at hj
    have t : (2:ℝ)^(j+1) ≤ 2^K := pow_le_pow_right₀ (by norm_num) (by omega)
    have t' : 4 * l * (2:ℝ)^(j+1) ≤ 1 := (mul_le_mul_of_nonneg_left t (by positivity)).trans s
    have c := g j (by omega) (2^(j+1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      (by rwa [two_pow])
    rw [two_pow] at c
    have n : √(1+(j:ℝ)) ≤ √(1+K) := sqrt_le_sqrt (by
      have : (j:ℝ) ≤ K := by exact_mod_cast hj.2.le
      linarith only [this])
    have d := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left n
      (show (0:ℝ) ≤ 2400 by norm_num)).trans hm) (show 0 ≤ √l * √((2:ℝ)^(j+1)) by positivity)
    linarith only [c,d]
  unfold tips
  linarith only [a',b]

/-- The loss at the scales far below 2^J. The first term is the sum of the costs, and the second
one contains all errors. -/
theorem chain (h : Planar l f) {J : ℕ} (g : ∀ j < J, Good l f j) : ∀ k : ℕ, k+2 ≤ J →
    ∀ R : ℕ, 2^J ≤ R → 4 * l * R ≤ 1 → √(f R (2^k)) ≤
      √(exp 1 * (1+2*k) * (l*R)) + 84 * (2400 * √(1+J)) * (√l * √((2:ℝ)^k)) := by
  have hl := h.pos
  intro k
  induction k with
  | zero =>
    intro _ R _ sR
    have a := sqrt_le_sqrt (h.one R sR)
    have b : 0 ≤ 84 * (2400 * √(1+(J:ℝ))) * (√l * √((2:ℝ)^0)) := by positivity
    have e : exp 1 * (1+2*((0:ℕ):ℝ)) * (l*R) = exp 1 * l * R := by push_cast; ring
    rw [e]
    exact a.trans (le_add_of_nonneg_right b)
  | succ k ih =>
    intro hk R hR sR
    have p1 : 2^(k+1) ≤ R := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hR
    have p2 : 4 * 2^k ≤ R := by
      refine le_trans (le_of_eq ?_) ((Nat.pow_le_pow_right (by norm_num)
        (show k+2 ≤ J by omega)).trans hR)
      ring
    have p1' : (2:ℝ)^(k+1) ≤ R := by exact_mod_cast p1
    have w0 : (0:ℝ) < 2^k := by positivity
    have sp := h.split k R (2^(k+1)) p2 p1 sR
    have x := ih (by omega) R hR sR
    have kJ : √(1+(k:ℝ)) ≤ √(1+J) := sqrt_le_sqrt (by
      have : (k:ℝ) ≤ J := by exact_mod_cast (show k ≤ J by omega)
      linarith only [this])
    set m := 2400 * √(1+(J:ℝ)) with hm
    have km : 2400 * √(1+(k:ℝ)) ≤ m := mul_le_mul_of_nonneg_left kJ (by norm_num)
    have s1 : 4 * l * (2:ℝ)^(k+1) ≤ 1 := (mul_le_mul_of_nonneg_left p1' (by positivity)).trans sR
    have t := tips_le (f := f) hl km (fun j hj => g j (by omega)) (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) s1
      exact pow_le_pow_right₀ (by norm_num) (by omega))
    have t0 := tips_nonneg (f := f) k
    have u := g k (by omega) (2^(k+1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      (by rwa [two_pow])
    rw [two_pow] at u
    have r2 : √((2:ℝ)^(k+1)) = √2 * √((2:ℝ)^k) := by
      rw [← sqrt_mul (by norm_num),pow_succ,mul_comm]
    rw [r2] at u ⊢
    rw [two_pow] at sp
    have m0 : 0 ≤ m := by positivity
    set s := √l * √((2:ℝ)^k) with hs
    have s0 : 0 ≤ s := by positivity
    have ss : s^2 = l * 2^k := by rw [hs,mul_pow,sq_sqrt hl,sq_sqrt w0.le]
    have ms : 0 ≤ m*s := by positivity
    have u' : √(f (2^(k+1)) (2^k)) ≤ m * (√2*s) := by
      refine u.trans ((mul_le_mul_of_nonneg_right km (by positivity)).trans_eq ?_)
      rw [hs]
      ring
    have e := exp_one_lt_d9
    have e0 := exp_pos (1:ℝ)
    have lR : 0 ≤ l*(R:ℝ) := by positivity
    have cost : exp 1 * l * 2^(k+1) * (R/2^k + 4*k) =
        2 * exp 1 * (l*R) + 8 * exp 1 * k * (l * 2^k) := by
      rw [pow_succ]
      field_simp
      ring
    have d : √(8 * exp 1 * k * (l * 2^k)) ≤ m/100 * s := by
      rw [sqrt_le_left (by positivity),mul_pow,ss]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have q : (m/100)^2 = 576 * (1+J) := by
        rw [hm]
        have := sq_sqrt (show (0:ℝ) ≤ 1+J by positivity)
        linear_combination 576 * this
      have kj : (k:ℝ) ≤ J := by exact_mod_cast (show k ≤ J by omega)
      have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have := mul_le_mul_of_nonneg_right e.le k0
      rw [q]
      linarith only [this,kj,k0]
    have big : √((√(f R (2^k)) + 4 * tips f k)^2 + exp 1 * l * 2^(k+1) * (R/2^k + 4*k)) ≤
        √(exp 1 * (1+2*((k+1 : ℕ):ℝ)) * (l*R)) + 102 * (m*s) + m/100 * s := by
      rw [cost]
      have y : √(f R (2^k)) + 4 * tips f k ≤ √(exp 1 * (1+2*k) * (l*R)) + 102 * (m*s) := by
        linarith only [x,t]
      have z := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (by positivity)) y 2
      refine (sqrt_le_sqrt (add_le_add_left z _)).trans ((root_shift (by positivity)
        (by positivity) (by positivity) (by positivity)).trans ?_)
      have c : exp 1 * (1+2*k) * (l*R) + 2 * exp 1 * (l*R) =
          exp 1 * (1+2*((k+1 : ℕ):ℝ)) * (l*R) := by push_cast; ring
      rw [c]
      linarith only [d]
    have two : (1.4142:ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    have v := mul_le_mul_of_nonneg_right two ms
    linarith only [sp,big,u',t,v,ms]

/-- **The bound at every scale.** -/
theorem good (h : Planar l f) (J : ℕ) : Good l f J := by
  induction J using Nat.strong_induction_on with
  | _ J g =>
  have hl := h.pos
  have e := exp_one_lt_d9
  have e0 := exp_pos (1:ℝ)
  intro R hR sR
  have lR : 0 ≤ l*(R:ℝ) := by positivity
  rcases Nat.lt_or_ge 20 J with c | c
  swap
  · have a := h.linear R (2^J)
    have b := h.one R sR
    have p : ((2^J : ℕ) : ℝ) ≤ 1048576 := by
      have : 2^J ≤ 2^20 := Nat.pow_le_pow_right (by norm_num) c
      exact_mod_cast this
    have n : (1:ℝ) ≤ √(1+J) := le_sqrt_of_sq_le (by
      have : (0:ℝ) ≤ J := Nat.cast_nonneg J
      linarith only [this])
    have x : √(f R (2^J)) ≤ 2400 * (√l * √R) := by
      rw [show (2400:ℝ) = √(2400^2) by rw [sqrt_sq (by norm_num)],← sqrt_mul hl,
        ← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt (a.trans ?_)
      calc _ ≤ ((2^J : ℕ) : ℝ) * (exp 1 * l * R) := by gcongr
        _ ≤ 1048576 * (exp 1 * l * R) := by gcongr
        _ ≤ 1048576 * (2.7182818286 * l * R) := by gcongr
        _ ≤ _ := by linarith only [lR]
    have y := mul_le_mul_of_nonneg_right n (show 0 ≤ 2400 * (√l * √R) by positivity)
    linarith only [x,y]
  obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le' c.le
  have w0 : (0:ℝ) < 2^K := by positivity
  have p : (2:ℝ)^(K+20) = 1048576 * 2^K := by rw [pow_add]; norm_num [mul_comm]
  have hR' : (2:ℝ)^(K+20) ≤ R := by exact_mod_cast hR
  have p2 : 4 * 2^K ≤ R := by
    refine le_trans (le_of_eq ?_) ((Nat.pow_le_pow_right (by norm_num)
      (show K+2 ≤ K+20 by omega)).trans hR)
    ring
  have sT : 4 * l * (2:ℝ)^(K+20) ≤ 1 := (mul_le_mul_of_nonneg_left hR' (by positivity)).trans sR
  have sp := h.split K R (2^(K+20)) p2 hR sR
  have x := chain h g K (by omega) R hR sR
  have y := chain h g K (by omega) (2^(K+20)) le_rfl (by rwa [two_pow])
  have KJ : (K:ℝ) ≤ ((K+20 : ℕ):ℝ) := by exact_mod_cast (show K ≤ K+20 by omega)
  have t := tips_le (f := f) (K := K) (m := 2400 * √(1+((K+20 : ℕ):ℝ))) hl
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [KJ])) (by norm_num))
    (fun j hj => g j (by omega)) (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) sT
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  have t0 := tips_nonneg (f := f) K
  rw [two_pow] at sp y
  have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  set n := √(1+((K+20 : ℕ):ℝ)) with hn
  have n0 : 0 ≤ n := sqrt_nonneg _
  have nn : n^2 = 1+((K+20 : ℕ):ℝ) := sq_sqrt (by positivity)
  set z := √l * √(R:ℝ) with hz
  have z0 : 0 ≤ z := by positivity
  have zz : z^2 = l*R := by rw [hz,mul_pow,sq_sqrt hl,sq_sqrt (Nat.cast_nonneg R)]
  have small : √l * √((2:ℝ)^K) ≤ z/1024 := by
    have q : √((2:ℝ)^K) ≤ √R/1024 := by
      rw [sqrt_le_left (by positivity),div_pow,sq_sqrt (Nat.cast_nonneg R)]
      linarith only [hR',p]
    refine (mul_le_mul_of_nonneg_left q (sqrt_nonneg l)).trans_eq ?_
    rw [hz]
    ring
  have flat {r : ℝ} (hr : l*r ≤ l*R) : √(exp 1 * (1+2*K) * (l*r)) ≤ 2.34 * n * z := by
    rw [sqrt_le_left (by positivity),mul_pow,mul_pow,nn,zz]
    have a : exp 1 * (1+2*K) ≤ 2.34^2 * (1+((K+20 : ℕ):ℝ)) := by
      have := mul_le_mul_of_nonneg_right e.le (show 0 ≤ 1+2*(K:ℝ) by positivity)
      push_cast
      linarith only [this,k0]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (mul_le_mul_of_nonneg_right a lR)
  have f1 := flat (le_refl (l*(R:ℝ)))
  have f2 := flat (mul_le_mul_of_nonneg_left hR' hl)
  have cost : √(exp 1 * l * 2^(K+20) * (R/2^K + 4*K)) ≤ 1689 * n * z := by
    rw [sqrt_le_left (by positivity),mul_pow,mul_pow,nn,zz]
    have a : exp 1 * l * 2^(K+20) * (R/2^K + 4*K) =
        exp 1 * (1048576 * (l*R) + 4*K*(l*2^(K+20))) := by
      rw [p]
      field_simp
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' hl)
      (show (0:ℝ) ≤ 4*K by positivity)
    have c1 : 0 ≤ (K:ℝ)*(l*R) := by positivity
    have c2 : 1048576 * (l*R) + 4*K*(l*2^(K+20)) ≤ 1048576 * ((1+K)*(l*R)) := by
      linarith only [b,c1]
    have c3 : 0 ≤ (1+(K:ℝ))*(l*R) := by positivity
    rw [a]
    refine (mul_le_mul_of_nonneg_left c2 e0.le).trans ((mul_le_mul_of_nonneg_right e.le
      (by positivity)).trans ?_)
    push_cast
    linarith only [c3,lR]
  have big := root_plus (x := √(f R (2^K)) + 4 * tips f K)
    (c := exp 1 * l * 2^(K+20) * (R/2^K + 4*K)) (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_left small (show 0 ≤ 2400*n by positivity)
  have nz : 0 ≤ n*z := by positivity
  linarith only [sp,x,y,t,big,cost,f1,f2,v,nz]

theorem square (h : Planar l f) (J : ℕ) {R : ℕ} (hR : 2^J ≤ R) (sR : 4 * l * R ≤ 1) :
    f R (2^J) ≤ 5760000 * (1+J) * (l * R) := by
  have hl := h.pos
  have b := pow_le_pow_left₀ (sqrt_nonneg _) (good h J R hR sR) 2
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hl,sq_sqrt (Nat.cast_nonneg R),
    sq_sqrt (show (0:ℝ) ≤ 1+J by positivity)] at b
  have q : f R (2^J) ≤ √(f R (2^J))^2 := by
    rcases le_total 0 (f R (2^J)) with p | p
    · rw [sq_sqrt p]
    exact p.trans (sq_nonneg _)
  linarith only [b,q]

/-- **The loss of every loop with sides T ≤ R ≤ 1/(8 l).** -/
theorem loss (h : Planar l f) {R T : ℕ} (hR : 1 ≤ R) (hT : T ≤ R) (sR : 8 * l * R ≤ 1) :
    f R T ≤ 11520000 * (1 + Nat.clog 2 T) * (l * R) := by
  let J := Nat.clog 2 T
  have a : T ≤ 2^J := Nat.le_pow_clog (by norm_num) T
  have b : 2^J ≤ 2*R := by
    rcases Nat.lt_or_ge T 2 with c | c
    · have : J = 0 := Nat.clog_of_right_le_one (by omega) 2
      rw [this]
      omega
    have d := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := T) (by omega)
    have e : 0 < J := Nat.clog_pos (by norm_num) c
    have k : 2^J = 2 * 2^(J-1) := by rw [← pow_succ',Nat.sub_add_cancel e]
    have g : 2^(J-1) < T := d
    omega
  have m : ((2*R : ℕ) : ℝ) = 2*R := by push_cast; ring
  have c := square h J b (by rw [m]; linarith only [sR])
  rw [m] at c
  have d := (h.right R a).trans (h.left (2^J) (show R ≤ 2*R by omega))
  dsimp only at d
  change f R T ≤ 11520000 * (1 + (J:ℝ)) * (l * R)
  linarith only [c,d]

/-- For small l there is a square loop with loss at most 1/2 and small loss per unit of area. -/
theorem area (h : Planar l f) (l0 : 0 < l) (small : 11520000 * l ≤ 1) : ∃ J : ℕ,
    f (2^J) (2^J) ≤ 1/2 ∧ 2 * f (2^J) (2^J) ≤
      10^16 * l^2 * log (1/l)^2 * (((2^J : ℕ) : ℝ) * ((2^J : ℕ) : ℝ)) := by
  let p (J : ℕ) : Prop := 11520000 * (1+(J:ℝ)) * l * 2^J ≤ 1
  obtain ⟨J,a,b⟩ : ∃ J, p J ∧ ¬ p (J+1) := by
    by_contra q
    push Not at q
    have all (J : ℕ) : p J := by
      induction J with
      | zero => simp only [p]; push_cast; linarith only [small]
      | succ J ih => exact q J ih
    obtain ⟨n,hn⟩ := exists_nat_gt (1/l)
    rw [div_lt_iff₀ l0] at hn
    have a := all n
    simp only [p] at a
    have c : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have d : 0 ≤ (1+(n:ℝ))*l := by positivity
    have := mul_le_mul_of_nonneg_left c d
    linarith only [this,a,hn,l0,d]
  simp only [p,not_le] at a b
  have w : (0:ℝ) < 2^J := by positivity
  have j0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have y : 0 < l * (2:ℝ)^J := by positivity
  have jy : 0 ≤ (J:ℝ) * (l * 2^J) := by positivity
  have s := square h J le_rfl (by rw [two_pow]; linarith only [a,y,jy])
  rw [two_pow] at s
  have half : 2 * f (2^J) (2^J) ≤ 1 := by linarith only [s,a]
  refine ⟨J,by linarith only [half],half.trans ?_⟩
  rw [two_pow]
  have L1 : (J:ℝ) * log 2 ≤ log (1/l) := by
    rw [← log_pow]
    refine log_le_log w ?_
    rw [le_div_iff₀ l0]
    linarith only [a,y,jy]
  have L2 : 2 * log 2 ≤ log (1/l) := by
    rw [show 2 * log 2 = log (2^2) by rw [log_pow]; norm_num]
    refine log_le_log (by norm_num) ?_
    rw [le_div_iff₀ l0]
    linarith only [small,l0]
  have two := log_two_gt_d9
  have L3 : 2+(J:ℝ) ≤ 3 * log (1/l) := by
    have := mul_le_mul_of_nonneg_right two.le j0
    linarith only [this,L1,L2,two]
  have c : 1 ≤ 69120000 * log (1/l) * (l * 2^J) := by
    have e := mul_le_mul_of_nonneg_right L3 y.le
    push_cast at b
    rw [pow_succ] at b
    linarith only [b,e]
  have d := pow_le_pow_left₀ zero_le_one c 2
  have z : 0 ≤ l^2 * log (1/l)^2 * ((2:ℝ)^J * 2^J) := by positivity
  linarith only [d,z]

end

end Theory.WilsonScaleLog
