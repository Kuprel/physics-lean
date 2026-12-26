import Mathlib
import math.Irreducible

/-!
# Induction over scales for the loss of a rectangular loop

Let ℓ(R,T) = 1 - W(R,T) be the loss of the normalized R × T Wilson loop at weak coupling, and let
l be N/β. The hypotheses are the facts about ℓ which come from reflection positivity and from
averages over paths with small overlap: ℓ is monotone in each side, ℓ(R,T) ≤ T ℓ(R,1),
ℓ(R,1) ≤ e l R, and one inequality (`split`) that compares T with a smaller scale 2^J.

They imply ℓ(R,T) ≤ C l R exp(C √J) for T ≤ 2^J ≤ R and 4 l R ≤ 1, with an absolute constant C
(`loss`). With R close to 1/l this gives a square loop with -log W ≤ 1 and area of order
l^(-2 + o(1)), hence the bound for the string tension.
-/

set_option autoImplicit false

namespace Theory.WilsonScaleStep
open Real Finset
noncomputable section

/-- The facts about the loss that enter the induction. -/
structure Loss (l : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  pos : 0 ≤ l
  left : ∀ T, Monotone fun R => f R T
  right : ∀ R, Monotone (f R)
  linear : ∀ R T, f R T ≤ T * f R 1
  one : ∀ R : ℕ, 4 * l * R ≤ 1 → f R 1 ≤ exp 1 * l * R
  split : ∀ J R T : ℕ, 4 * 2^J ≤ R → T ≤ R → 4 * l * R ≤ 1 →
    √(f R T) ≤ √2 * (√(f R (2^J)) + 2 * ∑ j ∈ Ico 1 J, √(f (2^(j+1)) (2^j))) +
      √(exp 1 * l * T * (2 + 6*J + R/2^J))

/-- The bound at all scales up to 2^J, in units of √(l R). -/
def Bound (l : ℝ) (f : ℕ → ℕ → ℝ) (J : ℕ) (M : ℝ) : Prop :=
  ∀ j ≤ J, ∀ R : ℕ, 2^j ≤ R → 4 * l * R ≤ 1 → √(f R (2^j)) ≤ M * √(l * R)

theorem roots (J : ℕ) : ∑ j ∈ Ico 1 J, √((2:ℝ)^(j+1)) ≤ 7/2 * √((2:ℝ)^J) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h
      simp
    rw [sum_Ico_succ_top h]
    have a : √((2:ℝ)^(J+1)) = √((2:ℝ)^J) * √2 := by
      rw [pow_succ,sqrt_mul (by positivity)]
    have b : (1.414 : ℝ) ≤ √2 := by
      rw [show (1.414:ℝ) = √(1.414^2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    rw [a]
    nlinarith only [ih,b,sqrt_nonneg ((2:ℝ)^J)]

variable {l : ℝ} {f : ℕ → ℕ → ℝ}

theorem base (h : Loss l f) (k : ℕ) {j : ℕ} (hj : j ≤ k) {R : ℕ} (hR : 4 * l * R ≤ 1) :
    √(f R (2^j)) ≤ √(exp 1 * 2^k) * √(l * R) := by
  have hl := h.pos
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  have a := h.linear R (2^j)
  have b := h.one R hR
  have c : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
  push_cast at a
  calc _ ≤ _ := a
    _ ≤ (2:ℝ)^j * (exp 1 * l * R) := by gcongr
    _ ≤ (2:ℝ)^k * (exp 1 * l * R) := by gcongr
    _ = _ := by ring

theorem recur (h : Loss l f) {k J : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 0 ≤ M) (b : Bound l f J M) :
    Bound l f (J+k) (8 * M + √(exp 1 * (2^k + 2 + 6*J))) := by
  have hl := h.pos
  intro j hj R hR sR
  by_cases c : j ≤ k
  · refine (base h k c sR).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    have : √(exp 1 * 2^k) ≤ √(exp 1 * (2^k + 2 + 6*J)) := by
      refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      have : (0:ℝ) ≤ J := J.cast_nonneg
      linarith only [this]
    linarith only [this,hM]
  obtain ⟨i,rfl⟩ : ∃ i, j = i + k := ⟨j-k,by omega⟩
  have hi : i ≤ J := by omega
  have pk : 4 ≤ 2^k := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hk
  have four : 4 * 2^i ≤ R := by
    refine le_trans ?_ hR
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ pk
  have s := h.split i R (2^(i+k)) four hR sR
  have t1 := b i hi R (by omega) sR
  have t2 : ∑ j ∈ Ico 1 i, √(f (2^(j+1)) (2^j)) ≤ M * √l * (7/2 * √((2:ℝ)^i)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (roots i) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mem_Ico] at hj
    have p : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have q : (2^(j+1) : ℕ) ≤ R := by omega
    have q' : ((2^(j+1) : ℕ) : ℝ) ≤ R := by exact_mod_cast q
    have := b j (by omega) (2^(j+1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      (le_trans (mul_le_mul_of_nonneg_left q' (by positivity)) sR)
    push_cast at this
    rwa [sqrt_mul hl,← mul_assoc] at this
  have t3 : √((2:ℝ)^i) ≤ √R / 2 := by
    rw [le_div_iff₀ (by norm_num),show √((2:ℝ)^i) * 2 = √(4 * 2^i) by
      rw [sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]; ring]
    exact sqrt_le_sqrt (by exact_mod_cast four)
  have t4 : √(exp 1 * l * ((2^(i+k) : ℕ) : ℝ) * (2 + 6*i + R/2^i)) ≤
      √(exp 1 * (2^k + 2 + 6*J)) * √(l * R) := by
    rw [← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    have r : ((2^(i+k) : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    have r2 : ((2^(i+k) : ℕ) : ℝ) * (R/2^i) = 2^k * R := by
      push_cast
      rw [pow_add]
      field_simp
    have r3 : (i:ℝ) ≤ J := by exact_mod_cast hi
    have r4 : ((2^(i+k) : ℕ) : ℝ) * (2 + 6*i + R/2^i) ≤ R * (2^k + 2 + 6*J) := by
      rw [mul_add,r2]
      have : ((2^(i+k) : ℕ) : ℝ) * (2 + 6*i) ≤ R * (2 + 6*J) := by gcongr
      linarith only [this]
    have := mul_le_mul_of_nonneg_left r4 (show 0 ≤ exp 1 * l by positivity)
    linarith only [this]
  have two : √2 ≤ 1.42 := by
    rw [show (1.42:ℝ) = √(1.42^2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have m : √l * √((2:ℝ)^i) ≤ √(l*R) / 2 := by
    rw [sqrt_mul hl]
    have := mul_le_mul_of_nonneg_left t3 (sqrt_nonneg l)
    linarith only [this]
  have n : √(f R (2^i)) + 2 * ∑ j ∈ Ico 1 i, √(f (2^(j+1)) (2^j)) ≤ 9/2 * (M * √(l*R)) := by
    have := mul_le_mul_of_nonneg_left m hM
    linarith only [t1,t2,this]
  have o : √2 * (√(f R (2^i)) + 2 * ∑ j ∈ Ico 1 i, √(f (2^(j+1)) (2^j))) ≤
      1.42 * (9/2 * (M * √(l*R))) := by gcongr
  have z : 0 ≤ M * √(l*R) := by positivity
  linarith only [s,o,t4,z]

theorem iterate (h : Loss l f) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Bound l f (m*k) (8^m * (m+1) * √(exp 1 * (2^k + 2 + 6*(m*k)))) := by
  induction m with
  | zero =>
    intro j hj R _ sR
    refine (base h k (by omega) sR).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul,zero_mul,mul_zero,add_zero]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
  | succ m ih =>
    have r := recur h hk (by positivity) ih
    rw [Nat.succ_mul]
    intro j hj R hR sR
    refine (r j hj R hR sR).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    push_cast
    have s : √(exp 1 * (2^k + 2 + 6*(m*k))) ≤ √(exp 1 * (2^k + 2 + 6*((m+1)*k))) := by
      refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      have : (0:ℝ) ≤ k := k.cast_nonneg
      linarith only [this]
    have t : (1:ℝ) ≤ 8^(m+1) := one_le_pow₀ (by norm_num)
    have z := sqrt_nonneg (exp 1 * (2^k + 2 + 6*((m+1)*k)) : ℝ)
    have u := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 8 * (8^m * (m+1)) by positivity)
    have v := mul_le_mul_of_nonneg_right t z
    rw [pow_succ] at v ⊢
    linarith only [s,u,v]

/-- The size of the constant after ⌈√J⌉ steps of length about √J. -/
theorem size (s : ℕ) : (8^(s+1) * ((s+1 : ℕ)+1) *
    √(exp 1 * (2^(s+2) + 2 + 6*((s+1 : ℕ)*(s+2 : ℕ)))) : ℝ)^2 ≤ exp 20 * exp (9*s) := by
  have hs : (0:ℝ) ≤ s := s.cast_nonneg
  have e (x : ℝ) : x + 1 ≤ exp x := add_one_le_exp x
  have two : (2:ℝ) ≤ exp 1 := by linarith only [e 1]
  have eight : (8:ℝ) ≤ exp (21/10) := by
    have a := exp_one_gt_d9
    have b := e (1/10)
    have c : exp (21/10) = exp 1 * exp 1 * exp (1/10) := by rw [← exp_add,← exp_add]; norm_num
    rw [c]
    nlinarith only [a,b,mul_pos (exp_pos (1:ℝ)) (exp_pos (1:ℝ))]
  have p8 : (8:ℝ)^(s+1) ≤ exp (21/10*(s+1)) := by
    calc (8:ℝ)^(s+1) ≤ exp (21/10)^(s+1) := by gcongr
      _ = _ := by rw [← exp_natCast_mul]; push_cast; ring_nf
  have p2 : (2:ℝ)^(s+2) ≤ exp (s+2) := by
    calc (2:ℝ)^(s+2) ≤ exp 1^(s+2) := by gcongr
      _ = _ := by rw [← exp_natCast_mul]; push_cast; ring_nf
  have a1 : ((s+1 : ℕ)+1 : ℝ) ≤ exp (s+1) := by push_cast; linarith only [e (s+1)]
  have a2 : ((s+2 : ℕ) : ℝ) ≤ exp (s+1) := by push_cast; linarith only [e (s+1)]
  have a3 : ((s+1 : ℕ) : ℝ) ≤ exp s := by push_cast; linarith only [e s]
  have mono {x y : ℝ} (h : x ≤ y) : exp x ≤ exp y := exp_le_exp.2 h
  have inner : (2^(s+2) + 2 + 6*((s+1 : ℕ)*(s+2 : ℕ)) : ℝ) ≤ exp (2*s+5) := by
    have b1 := p2.trans (mono (show (s:ℝ)+2 ≤ 2*s+2 by linarith only [hs]))
    have b2 : (1:ℝ) ≤ exp (2*s+2) := one_le_exp (by positivity)
    have b3 : ((s+1 : ℕ) : ℝ) * ((s+2 : ℕ) : ℝ) ≤ exp (2*s+2) := by
      calc _ ≤ exp s * exp (s+1) := mul_le_mul a3 a2 (Nat.cast_nonneg _) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add]; exact mono (by linarith only)
    have b4 : (9:ℝ) ≤ exp 3 := by
      have a := exp_one_gt_d9
      have c : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add,← exp_add]; norm_num
      rw [c]
      nlinarith only [a,mul_pos (exp_pos (1:ℝ)) (exp_pos (1:ℝ))]
    have b5 : exp (2*(s:ℝ)+5) = exp 3 * exp (2*s+2) := by rw [← exp_add]; ring_nf
    rw [b5]
    have := mul_le_mul_of_nonneg_right b4 (exp_pos (2*(s:ℝ)+2)).le
    linarith only [b1,b2,b3,this]
  rw [mul_pow,sq_sqrt (by positivity)]
  have o : (8^(s+1) * ((s+1 : ℕ)+1) : ℝ) ≤ exp (21/10*(s+1)) * exp (s+1) :=
    mul_le_mul p8 a1 (by positivity) (exp_pos _).le
  calc _ ≤ (exp (21/10*(s+1)) * exp (s+1))^2 * (exp 1 * exp (2*s+5)) := by gcongr
    _ ≤ _ := by
      rw [pow_two,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add]
      exact mono (by linarith only [hs])

/-- **The loss at every scale**, with one absolute constant. -/
theorem loss (h : Loss l f) {J R : ℕ} (hR : 2^J ≤ R) (sR : 4 * l * R ≤ 1) :
    f R (2^J) ≤ exp 20 * exp (9 * √J) * (l * R) := by
  have hl := h.pos
  let s := Nat.sqrt J
  have hJ : J ≤ (s+1)*(s+2) := by
    have := Nat.sqrt_lt'.1 (Nat.lt_succ_self (Nat.sqrt J))
    nlinarith only [this]
  have b := iterate h (k := s+2) (by omega) (s+1) J hJ R hR sR
  have c := size s
  have q : f R (2^J) ≤ √(f R (2^J))^2 := by
    rcases le_total 0 (f R (2^J)) with p | p
    · rw [sq_sqrt p]
    · exact p.trans (sq_nonneg _)
  have d := pow_le_pow_left₀ (sqrt_nonneg _) b 2
  rw [mul_pow,sq_sqrt (show 0 ≤ l * (R:ℝ) by positivity)] at d
  have e : exp (9*(s:ℝ)) ≤ exp (9 * √J) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
  calc _ ≤ _ := q.trans d
    _ ≤ exp 20 * exp (9*s) * (l * R) := mul_le_mul_of_nonneg_right c (by positivity)
    _ ≤ _ := by gcongr

/-- A square loop of side 2^J then has -log W ≤ 2 (1 - W), per unit of area. -/
theorem area (h : Loss l f) {J : ℕ} (sR : 4 * l * (2^J : ℕ) ≤ 1)
    (small : exp 20 * exp (9 * √J) * (l * (2^J : ℕ)) ≤ 1/2) :
    -log (1 - f (2^J) (2^J)) / ((2^J : ℕ) * (2^J : ℕ)) ≤
      2 * (exp 20 * exp (9 * √J)) * l / (2^J : ℕ) := by
  have b := loss h le_rfl sR
  have p : (0:ℝ) < (2^J : ℕ) := by positivity
  have x : f (2^J) (2^J) ≤ 1/2 := b.trans small
  have g : -log (1 - f (2^J) (2^J)) ≤ 2 * (exp 20 * exp (9 * √J) * (l * (2^J : ℕ))) := by
    have q := one_sub_inv_le_log_of_pos (show 0 < 1 - f (2^J) (2^J) by linarith only [x])
    rcases le_total 0 (f (2^J) (2^J)) with z | z
    · have i : (1 - f (2^J) (2^J))⁻¹ ≤ 1 + 2 * f (2^J) (2^J) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [x])]
        nlinarith only [x,z]
      linarith only [q,i,b]
    · have : 0 ≤ log (1 - f (2^J) (2^J)) := log_nonneg (by linarith only [z])
      have hl := h.pos
      have w : 0 ≤ exp 20 * exp (9 * √J) * (l * (2^J : ℕ)) := by positivity
      linarith only [this,w]
  rw [div_le_div_iff₀ (by positivity) p]
  have := mul_le_mul_of_nonneg_right g p.le
  linarith only [this]

end

end Theory.WilsonScaleStep
