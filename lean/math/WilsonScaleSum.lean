import math.WilsonScaleStep

/-!
# Induction over scales without a loss

Let ℓ(R,T) be the loss of the normalized R × T Wilson loop and let l be N/β, as in
`math.WilsonScaleStep`. The hypothesis `split` of this file is stronger: the loss at the scale T is
compared with the loss at a smaller scale w = 4^K with the coefficient 1, and all other terms are
small unless T is close to R. This needs averages over paths which are spread in two transverse
directions, by w in one of them and by √w in the other.

Then the errors of all scales have a finite sum, and ℓ(R,T) ≤ C l R for T ≤ R and 4 l R ≤ 1, with an
absolute constant C (`loss`). There is no logarithm.
-/

set_option autoImplicit false

namespace Theory.WilsonScaleSum
open Real Finset
noncomputable section

/-- The facts about the loss that enter the induction. -/
structure Spread (l : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  pos : 0 ≤ l
  left : ∀ T, Monotone fun R => f R T
  right : ∀ R, Monotone (f R)
  linear : ∀ R T, f R T ≤ T * f R 1
  one : ∀ R : ℕ, 4 * l * R ≤ 1 → f R 1 ≤ exp 1 * l * R
  split : ∀ K R T : ℕ, 16 * 4^K ≤ R → 4^K ≤ T → T ≤ R → 4 * l * R ≤ 1 →
    √(f R T) ≤ √(f R (4^K)) + 2 * √(f T (4^K)) + 10 * √(f (4^K) (4^K)) +
      16 * ∑ j ∈ Ico 1 (2*K), √(f (2^(j+1)) (2^j)) +
      √(exp 1 * l * T * (84 + R/8^K)) + √(2 * exp 1 * l * 2^K * (R/4^K + 8*K))

/-- The bound at the scale 4^K. -/
def Good (l : ℝ) (f : ℕ → ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ R : ℕ, 4^K ≤ R → 4 * l * R ≤ 1 → √(f R (4^K)) ≤ 1400 * √(l * R)

variable {l : ℝ} {f : ℕ → ℕ → ℝ}

theorem root_pow (hl : 0 ≤ l) (K : ℕ) : √(l * (4^K : ℕ)) = √l * 2^K := by
  rw [sqrt_mul hl]
  congr 1
  rw [show (((4^K : ℕ)) : ℝ) = (2^K)^2 by push_cast; rw [← pow_mul,mul_comm K 2,pow_mul]; norm_num]
  exact sqrt_sq (by positivity)

theorem root_le {l : ℝ} (hl : 0 ≤ l) {K R : ℕ} (h : 4^K ≤ R) : √l * 2^K ≤ √(l * R) := by
  rw [← root_pow hl]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hl)

/-- The first scales. -/
theorem base (h : Spread l f) {K : ℕ} (hK : K ≤ 8) : Good l f K := by
  intro R _ sR
  have hl := h.pos
  have a := h.linear R (4^K)
  have b := h.one R sR
  have e := exp_one_lt_d9
  have p : ((4^K : ℕ) : ℝ) ≤ 65536 := by
    have : 4^K ≤ 4^8 := Nat.pow_le_pow_right (by norm_num) hK
    exact_mod_cast this
  have x0 : 0 ≤ l * (R:ℝ) := by positivity
  rw [show (1400:ℝ) = √(1400^2) by rw [sqrt_sq (by norm_num)],← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt (a.trans ?_)
  calc _ ≤ ((4^K : ℕ) : ℝ) * (exp 1 * l * R) := by gcongr
    _ ≤ 65536 * (exp 1 * l * R) := by gcongr
    _ ≤ 65536 * (2.7182818286 * l * R) := by gcongr
    _ ≤ _ := by linarith only [x0]

/-- The terms of the ends of the paths. -/
theorem ends (h : Spread l f) {K : ℕ} (g : ∀ j ≤ K, Good l f j) (s : 4 * l * (4^K : ℕ) ≤ 1) :
    10 * √(f (4^K) (4^K)) + 16 * ∑ j ∈ Ico 1 (2*K), √(f (2^(j+1)) (2^j)) ≤
      92400 * (√l * 2^K) := by
  have hl := h.pos
  have a := g K le_rfl (4^K) le_rfl s
  rw [root_pow hl] at a
  have b : ∑ j ∈ Ico 1 (2*K), √(f (2^(j+1)) (2^j)) ≤ 1400 * √l * (7/2 * √((2:ℝ)^(2*K))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (WilsonScaleStep.roots (2*K)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mem_Ico] at hj
    have t : 2^(j+1) ≤ 4^K := by
      rw [show 4^K = 2^(2*K) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have t' : 4 * l * ((2^(j+1) : ℕ) : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast t) (by positivity)).trans s
    have e : 1400 * √l * √((2:ℝ)^(j+1)) = 1400 * √(l * ((2^(j+1) : ℕ) : ℝ)) := by
      rw [sqrt_mul hl]
      push_cast
      ring
    rw [e]
    rcases Nat.even_or_odd' j with ⟨i,rfl | rfl⟩
    · have c : 2^(2*i) = 4^i := by rw [pow_mul]; norm_num
      rw [c]
      exact g i (by omega) _ (by rw [← c]; exact Nat.pow_le_pow_right (by norm_num) (by omega)) t'
    have c : 2^(2*i+1+1) = 4^(i+1) := by
      rw [show 2*i+1+1 = 2*(i+1) by ring,pow_mul]; norm_num
    have d := g (i+1) (by omega) (2^(2*i+1+1)) c.ge t'
    refine le_trans (sqrt_le_sqrt (h.right _ ?_)) d
    rw [← c]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have c : √((2:ℝ)^(2*K)) = 2^K := by
    rw [mul_comm,pow_mul]
    exact sqrt_sq (by positivity)
  rw [c] at b
  linarith only [a,b]

theorem half_pow (K : ℕ) : 1/(2:ℝ)^K ≤ ((3/4:ℝ)^K)^2 := by
  rw [← pow_mul,mul_comm K 2,pow_mul,one_div,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) K

theorem half_line (K : ℕ) : (1 + K/2)/(2:ℝ)^K ≤ 4 * ((3/4:ℝ)^K)^2 := by
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/8 by norm_num) K
  have k : (0:ℝ) ≤ K := K.cast_nonneg
  have e : ((3/4:ℝ)^K)^2 = (1+1/8)^K / 2^K := by
    rw [← pow_mul,mul_comm K 2,pow_mul,← div_pow]
    norm_num
  rw [e,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [b,k]) (by positivity)

/-- The term which comes from the smaller of the two transverse directions. -/
theorem thin (hl : 0 ≤ l) {K R : ℕ} (hR : 16 * 4^K ≤ R) :
    √(2 * exp 1 * l * 2^K * (R/4^K + 8*K)) ≤ 4.7 * (3/4)^K * √(l * R) := by
  have e := exp_one_lt_d9
  have x0 : 0 ≤ l * (R:ℝ) := by positivity
  have two : (0:ℝ) < 2^K := by positivity
  have four : (4:ℝ)^K = 2^K * 2^K := by rw [← mul_pow]; norm_num
  have r : 16 * (2^K * 2^K) ≤ (R:ℝ) := by rw [← four]; exact_mod_cast hR
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt x0,mul_pow]
  have a : (2:ℝ)^K * (R/4^K + 8*K) ≤ R * ((1 + K/2)/2^K) := by
    rw [← mul_div_assoc,le_div_iff₀ two,four]
    have k : (0:ℝ) ≤ K := K.cast_nonneg
    have q := mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ K/2 by positivity)
    have i : (2:ℝ)^K * (R/(2^K*2^K) + 8*K) * 2^K = R + 8*K*(2^K*2^K) := by
      field_simp
    rw [i]
    linarith only [q]
  have b := a.trans (mul_le_mul_of_nonneg_left (half_line K) (Nat.cast_nonneg R))
  have q0 : 0 ≤ l * R * ((3/4:ℝ)^K)^2 := by positivity
  calc _ = 2 * exp 1 * (l * (2^K * (R/4^K + 8*K))) := by ring
    _ ≤ 2 * 2.7182818286 * (l * (R * (4 * ((3/4:ℝ)^K)^2))) := by gcongr
    _ ≤ _ := by linarith only [q0]

/-- The bound far from the diagonal. The first term does not grow with K. -/
theorem far (h : Spread l f) : ∀ K : ℕ, (∀ j < K, Good l f j) → ∀ R : ℕ, 4^K ≤ R → 4 * l * R ≤ 1 →
    √(f R (4^K)) ≤ (30 - 28 * (3/4)^K) * √(l * R) + 34600 * (√l * 2^K)
  | 0 => by
    intro _ R hR sR
    have b := h.one R sR
    have e := exp_one_lt_d9
    have hl := h.pos
    have x0 : 0 ≤ l * (R:ℝ) := by positivity
    have c : √(f R (4^0)) ≤ 2 * √(l * R) := by
      rw [show (2:ℝ) = √(2^2) by rw [sqrt_sq (by norm_num)],← sqrt_mul (by positivity),pow_zero]
      refine sqrt_le_sqrt (b.trans ?_)
      have := mul_le_mul_of_nonneg_right e.le x0
      linarith only [this,x0]
    have d := sqrt_nonneg l
    have i : (30 - 28 * (3/4:ℝ)^0) * √(l * R) + 34600 * (√l * 2^0) =
        2 * √(l * R) + 34600 * √l := by norm_num
    rw [i]
    linarith only [c,d]
  | 1 => by
    intro _ R hR sR
    have a := h.linear R (4^1)
    have b := h.one R sR
    have e := exp_one_lt_d9
    have hl := h.pos
    have x0 : 0 ≤ l * (R:ℝ) := by positivity
    have c : √(f R (4^1)) ≤ 9 * √(l * R) := by
      rw [show (9:ℝ) = √(9^2) by rw [sqrt_sq (by norm_num)],← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt (a.trans ?_)
      have := mul_le_mul_of_nonneg_right e.le x0
      push_cast
      linarith only [this,x0,b]
    have d := sqrt_nonneg l
    have i : (30 - 28 * (3/4:ℝ)^1) * √(l * R) + 34600 * (√l * 2^1) =
        9 * √(l * R) + 69200 * √l := by ring
    rw [i]
    linarith only [c,d]
  | K+2 => by
    intro g R hR sR
    have hl := h.pos
    have e := exp_one_lt_d9
    have p : 4^(K+2) = 16 * 4^K := by rw [pow_add]; ring
    have pR : 16 * 4^K ≤ R := p ▸ hR
    have r1 : 4^K ≤ R := by omega
    have q1 : ((4^K : ℕ) : ℝ) ≤ R := by exact_mod_cast r1
    have q2 : ((4^(K+2) : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    have m : 0 ≤ 4 * l := by positivity
    have s := h.split K R (4^(K+2)) pR (by omega) hR sR
    have t1 := far h K (fun j hj => g j (by omega)) R r1 sR
    have t2 := g K (by omega) (4^(K+2)) (by omega) ((mul_le_mul_of_nonneg_left q2 m).trans sR)
    rw [root_pow hl] at t2
    have n2 : (2:ℝ)^(K+2) = 4 * 2^K := by rw [pow_add]; ring
    rw [n2] at t2
    have t3 := ends h (K := K) (fun j hj => g j (by omega))
      ((mul_le_mul_of_nonneg_left q1 m).trans sR)
    have t4 := thin hl pR
    have x0 : 0 ≤ l * (R:ℝ) := by positivity
    have t5 : √(exp 1 * l * (4^(K+2) : ℕ) * (84 + R/8^K)) ≤
        61 * (√l * 2^K) + 6.6 * (3/4)^K * √(l * R) := by
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      have c : 0 ≤ 2 * (61 * (√l * 2^K)) * (6.6 * (3/4)^K * √(l * R)) := by positivity
      have u : (√l * 2^K)^2 = l * 4^K := by
        rw [mul_pow,sq_sqrt hl,← pow_mul,mul_comm K 2,pow_mul]
        norm_num
      have v : (6.6 * (3/4:ℝ)^K * √(l*R))^2 = 43.56 * (((3/4:ℝ)^K)^2 * (l*R)) := by
        rw [mul_pow,mul_pow,sq_sqrt x0]
        ring
      have w := mul_le_mul_of_nonneg_right (half_pow K) x0
      have y : (4:ℝ)^K * (R/8^K) = R * (1/2^K) := by
        rw [show (8:ℝ)^K = 4^K * 2^K by rw [← mul_pow]; norm_num]
        field_simp
      have z : exp 1 * l * ((4^(K+2) : ℕ) : ℝ) * (84 + R/8^K) =
          exp 1 * (1344 * (l * 4^K) + 16 * (1/2^K * (l * R))) := by
        push_cast
        rw [pow_add]
        linear_combination 16 * exp 1 * l * y
      have o : 0 ≤ 1344 * (l * (4:ℝ)^K) + 16 * (1/2^K * (l * R)) := by positivity
      have o' : 0 ≤ l * (4:ℝ)^K := by positivity
      have n := mul_le_mul_of_nonneg_right e.le o
      have n' : 0 ≤ ((3/4:ℝ)^K)^2 * (l*R) := by positivity
      rw [z,add_sq,mul_pow,u,v]
      linarith only [c,w,n,o',n']
    have q0 : 0 ≤ (3/4:ℝ)^K * √(l * R) := by positivity
    have s0 : 0 ≤ √l * (2:ℝ)^K := by positivity
    have n1 : (3/4:ℝ)^(K+2) = 9/16 * (3/4)^K := by rw [pow_add]; ring
    rw [n1,n2]
    linarith only [s,t1,t2,t3,t4,t5,q0,s0]

/-- **The loss at every scale is at most a constant times the perimeter.** -/
theorem good (h : Spread l f) (K : ℕ) : Good l f K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  rcases Nat.lt_or_ge K 9 with c | c
  · exact base h (by omega)
  obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le' c
  intro R hR sR
  have hl := h.pos
  have e := exp_one_lt_d9
  have p : 4^(K+9) = 262144 * 4^K := by rw [pow_add]; ring
  have r1 : 4^K ≤ R := by omega
  have q1 : ((4^K : ℕ) : ℝ) ≤ R := by exact_mod_cast r1
  have q2 : ((4^(K+9) : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
  have m : 0 ≤ 4 * l := by positivity
  have pR : 16 * 4^K ≤ R := by omega
  have s := h.split K R (4^(K+9)) pR (by omega) hR sR
  have g : ∀ j < K, Good l f j := fun j hj => ih j (by omega)
  have t1 := far h K g R r1 sR
  have t2 := far h K g (4^(K+9)) (by omega) ((mul_le_mul_of_nonneg_left q2 m).trans sR)
  have t3 := ends h (K := K) (fun j hj => ih j (by omega))
    ((mul_le_mul_of_nonneg_left q1 m).trans sR)
  have t4 := thin hl pR
  have x0 : 0 ≤ l * (R:ℝ) := by positivity
  have t5 : √(exp 1 * l * (4^(K+9) : ℕ) * (84 + R/8^K)) ≤ 845 * √(l * R) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt x0]
    have a : ((4^(K+9) : ℕ) : ℝ) * (R/8^K) ≤ 262144 * R := by
      have : ((4^(K+9) : ℕ) : ℝ) = 262144 * 4^K := by rw [p]; push_cast; ring
      rw [this,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) K)
        (Nat.cast_nonneg R)
    have b : ((4^(K+9) : ℕ) : ℝ) * (84 + R/8^K) ≤ 262228 * R := by linarith only [a,q2]
    calc _ = exp 1 * (l * (((4^(K+9) : ℕ) : ℝ) * (84 + R/8^K))) := by ring
      _ ≤ 2.7182818286 * (l * (262228 * R)) := by gcongr
      _ ≤ _ := by linarith only [x0]
  have s0 : 0 ≤ √l * (2:ℝ)^K := by positivity
  have y0 := sqrt_nonneg (l * (R:ℝ))
  have q3 : (0:ℝ) ≤ (3/4)^K := by positivity
  have q4 : (3/4:ℝ)^K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have u := root_le hl hR
  rw [pow_add] at u
  have v := root_pow hl (K+9)
  rw [pow_add] at v
  have w1 : (30 - 28 * (3/4:ℝ)^K) * √(l * R) ≤ 30 * √(l * R) :=
    mul_le_mul_of_nonneg_right (by linarith only [q3]) y0
  have w2 : (30 - 28 * (3/4:ℝ)^K) * √(l * (4^(K+9) : ℕ)) ≤ 30 * √(l * R) := by
    refine (mul_le_mul_of_nonneg_right (show _ ≤ (30:ℝ) by linarith only [q3])
      (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_left q2 hl
  have w3 : 4.7 * (3/4:ℝ)^K * √(l * R) ≤ 4.7 * √(l * R) :=
    mul_le_mul_of_nonneg_right (by linarith only [q4]) y0
  linarith only [s,t1,t2,t3,t4,t5,u,w1,w2,w3,s0,y0]

theorem square (h : Spread l f) (K : ℕ) {R : ℕ} (hR : 4^K ≤ R) (sR : 4 * l * R ≤ 1) :
    f R (4^K) ≤ 1960000 * (l * R) := by
  have hl := h.pos
  have b := pow_le_pow_left₀ (sqrt_nonneg _) (good h K R hR sR) 2
  rw [mul_pow,sq_sqrt (show 0 ≤ l * (R:ℝ) by positivity)] at b
  have q : f R (4^K) ≤ √(f R (4^K))^2 := by
    rcases le_total 0 (f R (4^K)) with p | p
    · rw [sq_sqrt p]
    · exact p.trans (sq_nonneg _)
  linarith only [b,q]

/-- **The loss of every loop with sides T ≤ R ≤ 1/(16 l).** -/
theorem loss (h : Spread l f) {R T : ℕ} (hR : 1 ≤ R) (hT : T ≤ R) (sR : 16 * l * R ≤ 1) :
    f R T ≤ 7840000 * (l * R) := by
  have hl := h.pos
  let K := Nat.clog 4 T
  have a : T ≤ 4^K := Nat.le_pow_clog (by norm_num) T
  have b : 4^K ≤ 4*R := by
    rcases Nat.lt_or_ge T 2 with c | c
    · have : K = 0 := Nat.clog_of_right_le_one (by omega) 4
      rw [this]
      omega
    have d := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) (x := T) (by omega)
    have e : 0 < K := Nat.clog_pos (by norm_num) c
    have k : 4^K = 4 * 4^(K-1) := by rw [← pow_succ',Nat.sub_add_cancel e]
    have g : 4^(K-1) < T := d
    omega
  have m : ((4*R : ℕ) : ℝ) = 4*R := by push_cast; ring
  have c := square h K b (by rw [m]; linarith only [sR])
  rw [m] at c
  have d := (h.right R a).trans (h.left (4^K) (show R ≤ 4*R by omega))
  dsimp only at d
  linarith only [c,d]

/-- For small l there is a square loop with loss at most 1/2 and small loss per unit of area. -/
theorem area (h : Spread l f) (l0 : 0 < l) (small : 3920000 * l ≤ 1) : ∃ K : ℕ,
    f (4^K) (4^K) ≤ 1/2 ∧
      2 * f (4^K) (4^K) ≤ 10^14 * l^2 * (((4^K : ℕ) : ℝ) * ((4^K : ℕ) : ℝ)) := by
  obtain ⟨K,a,b⟩ := exists_nat_pow_near (x := 1/(3920000*l)) (y := (4:ℝ))
    (by rwa [le_div_iff₀ (by positivity),one_mul]) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at a
  rw [div_lt_iff₀ (by positivity),pow_succ] at b
  have w : (0:ℝ) < 4^K := by positivity
  have c : ((4^K : ℕ) : ℝ) = 4^K := by push_cast; ring
  have y : 0 < l * (4:ℝ)^K := by positivity
  have s := square h K le_rfl (by rw [c]; linarith only [a,y])
  rw [c] at s
  refine ⟨K,by linarith only [s,a],?_⟩
  rw [c]
  have t := mul_le_mul_of_nonneg_left b.le (show 0 ≤ 3920000 * (l * (4:ℝ)^K) by positivity)
  have z : 0 ≤ l^2 * ((4:ℝ)^K * 4^K) := by positivity
  linarith only [s,t,z]

end

end Theory.WilsonScaleSum
