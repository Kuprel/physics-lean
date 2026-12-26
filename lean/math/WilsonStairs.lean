import Mathlib
import math.Irreducible

/-!
# Random staircases with small overlap

For 0 ≤ S,U < 2^J a staircase over the columns 0, …, R is given by its height

  height c = sum of the binary digits 2^i of S over the i < J with u_i ≤ c < R - u_i,

where u_i = 2^i + U mod 2^i. It rises from 0 to S and falls back to 0. Two staircases overlap in
a column where their heights agree, and in the vertical steps which they share.

If 4·2^J ≤ R then two staircases have at most 2R common steps (`shared_le`), and the mean number
of common steps of a fixed staircase with a random one is at most R/2^J + 4J (`shared_sum`).
Between the points u_i the height is constant (`height_level`), and there it is less than 2^i.
-/

set_option autoImplicit false

namespace Theory.WilsonStairs
open Finset

/-- The place of the step number i. -/
def place (U i : ℕ) : ℕ := 2^i + U % 2^i

/-- The binary digit i of S, with its value. -/
def digit (S i : ℕ) : ℕ := 2^i * (S / 2^i % 2)

/-- The height of the staircase in the column c. -/
def height (J R S U c : ℕ) : ℕ :=
  ∑ i ∈ range J, if place U i ≤ c ∧ place U i + c < R then digit S i else 0

theorem place_ge (U i : ℕ) : 2^i ≤ place U i := Nat.le_add_right _ _

theorem place_lt (U i : ℕ) : place U i < 2^(i+1) := by
  have := Nat.mod_lt U (show 0 < 2^i by positivity)
  unfold place
  rw [pow_succ]
  omega

theorem place_mono (U : ℕ) {i k : ℕ} (h : i < k) : place U i < place U k :=
  (place_lt U i).trans_le ((Nat.pow_le_pow_right two_pos h).trans (place_ge U k))

theorem place_top {U i J : ℕ} (h : i < J) : place U i < 2^J :=
  (place_lt U i).trans_le (Nat.pow_le_pow_right two_pos h)

theorem digit_le (S i : ℕ) : digit S i ≤ 2^i := by
  have : S / 2^i % 2 ≤ 1 := by omega
  exact (Nat.mul_le_mul_left _ this).trans_eq (mul_one _)

theorem digit_sum (S m : ℕ) : ∑ i ∈ range m, digit S i = S % 2^m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [sum_range_succ,ih,Nat.mod_pow_succ,digit]

variable {J R : ℕ}

theorem height_zero (S U : ℕ) : height J R S U 0 = 0 := by
  refine sum_eq_zero fun i _ => ite_eq_right fun h => ?_
  have := place_ge U i
  have : 0 < 2^i := by positivity
  omega

theorem height_end (S U : ℕ) : height J R S U R = 0 :=
  sum_eq_zero fun i _ => ite_eq_right fun h => by omega

/-- The digits with number less than m are visible in the height. -/
theorem height_mod {m c : ℕ} (hm : m ≤ J) (h : ∀ i < m, 2^(i+1) ≤ c+1 ∧ 2^(i+1) + c ≤ R)
    (S U : ℕ) : height J R S U c % 2^m = S % 2^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [height,sum_range_add]
  have a : ∑ i ∈ range m, (if place U i ≤ c ∧ place U i + c < R then digit S i else 0) =
      S % 2^m := by
    rw [← digit_sum]
    refine sum_congr rfl fun i hi => ite_eq_left ?_
    have := h i (mem_range.mp hi)
    have := place_lt U i
    omega
  have b : 2^m ∣ ∑ i ∈ range n,
      (if place U (m+i) ≤ c ∧ place U (m+i) + c < R then digit S (m+i) else 0) := by
    refine dvd_sum fun i _ => ?_
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow 2 (Nat.le_add_right m i)) _
    exact dvd_zero _
  rw [a,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp b,add_zero,Nat.mod_mod,Nat.mod_mod]

/-- The heights which are crossed by a vertical step. -/
def span (a b : ℕ) : Finset ℕ := Ico (min a b) (max a b)

theorem span_card_le {a b d : ℕ} (h : a ≤ b + d) (k : b ≤ a + d) : (span a b).card ≤ d := by
  rw [span,Nat.card_Ico]
  omega

/-- A vertical step occurs only at one of the places, and its size is at most 2^i. -/
theorem jump_le (S U c : ℕ) : (span (height J R S U c) (height J R S U (c+1))).card ≤
    ∑ i ∈ range J, 2^i * ((if place U i = c+1 then 1 else 0) +
      if place U i + (c+1) = R then 1 else 0) := by
  apply span_card_le
  · rw [height,height,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := digit_le S i
    split_ifs <;> omega
  rw [height,height,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := digit_le S i
  split_ifs <;> omega

theorem jump_at {S U c : ℕ} (h : height J R S U c ≠ height J R S U (c+1)) :
    ∃ i < J, place U i = c+1 ∨ place U i + (c+1) = R := by
  by_contra! k
  refine h (sum_congr rfl fun i hi => ?_)
  have := k i (mem_range.mp hi)
  refine if_congr ?_ rfl rfl
  omega

/-! ## Counting -/

theorem count_mod {m : ℕ} (h : m ≤ J) (a : ℕ) :
    ((range (2^J)).filter fun s => s % 2^m = a).card ≤ 2^(J-m) := by
  rw [← card_range (2^(J-m))]
  refine card_le_card_of_injOn (fun s => s / 2^m) (fun s hs => ?_) fun s hs t ht e => ?_
  · have hs := (mem_filter.mp (mem_coe.mp hs)).1
    rw [coe_range,Set.mem_Iio,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel h]
    exact mem_range.mp hs
  have hs := (mem_filter.mp (mem_coe.mp hs)).2
  have ht := (mem_filter.mp (mem_coe.mp ht)).2
  dsimp only at e
  rw [← Nat.div_add_mod s (2^m),← Nat.div_add_mod t (2^m),e,hs,ht]

theorem count_place {i : ℕ} (h : i < J) (a : ℕ) :
    ((range (2^J)).filter fun U => place U i = a).card ≤ 2^(J-i) := by
  refine le_trans (card_le_card fun U hU => ?_) (count_mod h.le (a - 2^i))
  have ⟨x,y⟩ := mem_filter.mp hU
  refine mem_filter.mpr ⟨x,?_⟩
  unfold place at y
  omega

/-- The staircases which step at the same column as a given one. -/
theorem count_jump (hR : 4 * 2^J ≤ R) (U : ℕ) {i c : ℕ} (hi : i < J)
    (h : place U i = c ∨ place U i + c = R) :
    ((range (2^J)).filter fun V => ∃ k < J, place V k = c ∨ place V k + c = R).card ≤
      2^(J-i) := by
  refine le_trans (card_le_card fun V hV => ?_) (count_place hi (place U i))
  obtain ⟨x,k,hk,y⟩ := mem_filter.mp hV
  refine mem_filter.mpr ⟨x,?_⟩
  have a := place_top (U := U) hi
  have b := place_top (U := V) hk
  have e : place V k = place U i := by omega
  have c1 : k = i := by
    rcases lt_trichotomy k i with q | q | q
    · have := (place_lt V k).trans_le (Nat.pow_le_pow_right two_pos q)
      have := place_ge U i
      omega
    · exact q
    have := (place_lt U i).trans_le (Nat.pow_le_pow_right two_pos q)
    have := place_ge V k
    omega
  rw [← c1]
  rw [c1] at e ⊢
  exact e

theorem count_height {m c : ℕ} (hm : m ≤ J) (h : ∀ i < m, 2^(i+1) ≤ c+1 ∧ 2^(i+1) + c ≤ R)
    (U y : ℕ) : ((range (2^J)).filter fun S => y = height J R S U c).card ≤ 2^(J-m) := by
  refine le_trans (card_le_card fun S hS => ?_) (count_mod hm (y % 2^m))
  have ⟨a,b⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨a,by rw [b,height_mod hm h]⟩

/-! ## A sum over the columns -/

/-- The number of columns whose level is small, with weights. -/
def rare (J c : ℕ) : ℕ := if c+1 < 2^J then 2^(J - Nat.log 2 (c+1)) else 0

theorem rare_sum (J : ℕ) : ∑ c ∈ range (2^J - 1), 2^(J - Nat.log 2 (c+1)) = J * 2^J := by
  suffices h : ∀ k ≤ J, ∑ c ∈ range (2^k - 1), 2^(J - Nat.log 2 (c+1)) = k * 2^J from h J le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have e : 2^(k+1) - 1 = (2^k - 1) + 2^k := by
      have : 0 < 2^k := by positivity
      rw [pow_succ]
      omega
    rw [e,sum_range_add,ih (by omega),add_mul,one_mul]
    congr 1
    have l : ∀ c ∈ range (2^k), 2^(J - Nat.log 2 (2^k - 1 + c + 1)) = 2^(J-k) := by
      intro c hc
      have hc := mem_range.mp hc
      have p : 0 < 2^k := by positivity
      rw [show 2^k - 1 + c + 1 = 2^k + c by omega,
        Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by rw [pow_succ]; omega)]
    rw [sum_congr rfl l,sum_const,card_range,smul_eq_mul,← pow_add]
    congr 1
    omega

theorem rare_total (J R : ℕ) : ∑ c ∈ range R, rare J c ≤ J * 2^J := by
  rw [← rare_sum]
  simp only [rare,← sum_filter]
  refine sum_le_sum_of_subset fun c hc => ?_
  have := (mem_filter.mp hc).2
  exact mem_range.mpr (by omega)

/-- The level of a column: the number of digits which are always visible. -/
def level (J R c : ℕ) : ℕ := min J (Nat.log 2 (min c (R-1-c) + 1))

theorem level_spec {c : ℕ} (hc : c < R) : ∀ i < level J R c, 2^(i+1) ≤ c+1 ∧ 2^(i+1) + c ≤ R := by
  intro i hi
  have a : 2^(i+1) ≤ min c (R-1-c) + 1 :=
    Nat.pow_le_of_le_log (by omega) (Nat.succ_le_of_lt (hi.trans_le (min_le_right _ _)))
  omega

theorem level_sum (J R : ℕ) : ∑ c ∈ range R, 2^(J - level J R c) ≤ R + 2 * (J * 2^J) := by
  have a : ∀ c ∈ range R, 2^(J - level J R c) ≤ 1 + (rare J c + rare J (R-1-c)) := by
    intro c _
    unfold level
    rcases le_total J (Nat.log 2 (min c (R-1-c) + 1)) with h | h
    · rw [min_eq_left h]
      simp
    rw [min_eq_right h]
    rcases h.eq_or_lt with h | h
    · rw [h]
      simp
    have p : min c (R-1-c) + 1 < 2^J := Nat.lt_pow_of_log_lt one_lt_two h
    rcases min_choice c (R-1-c) with q | q <;> rw [q] at p ⊢
    · have : rare J c = 2^(J - Nat.log 2 (c+1)) := ite_eq_left p
      omega
    have : rare J (R-1-c) = 2^(J - Nat.log 2 (R-1-c+1)) := ite_eq_left p
    omega
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_range_reflect (rare J) R]
  have := rare_total J R
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  omega

/-! ## Common steps -/

/-- The columns of equal height, and the common vertical steps, of two height functions. -/
def shared (R : ℕ) (h k : ℕ → ℕ) : ℕ :=
  ((range R).filter fun c => h c = k c).card +
    ∑ c ∈ range R, if k c ≠ k (c+1) then (span (h c) (h (c+1))).card else 0

theorem shared_le (hR : 4 * 2^J ≤ R) (S U : ℕ) (k : ℕ → ℕ) :
    shared R (height J R S U) k ≤ 2*R := by
  have a : ((range R).filter fun c => height J R S U c = k c).card ≤ R :=
    (card_filter_le _ _).trans_eq (card_range R)
  have b : ∑ c ∈ range R, (if k c ≠ k (c+1) then
      (span (height J R S U c) (height J R S U (c+1))).card else 0) ≤
        ∑ i ∈ range J, 2^i * 2 := by
    refine (sum_le_sum fun c _ => (?_ : _ ≤ ∑ i ∈ range J, 2^i *
      ((if place U i = c+1 then 1 else 0) + if place U i + (c+1) = R then 1 else 0))).trans ?_
    · split_ifs
      · exact jump_le S U c
      exact Nat.zero_le _
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,sum_add_distrib]
    refine Nat.mul_le_mul_left _ (show _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_)
    · rw [← card_filter]
      exact card_le_one.mpr fun x hx y hy => by
        have := (mem_filter.mp hx).2
        have := (mem_filter.mp hy).2
        omega
    rw [← card_filter]
    exact card_le_one.mpr fun x hx y hy => by
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
  have c : ∑ i ∈ range J, 2^i * 2 ≤ 2 * 2^J := by
    rw [← sum_mul,mul_comm]
    have := Nat.geomSum_eq (le_refl 2) J
    refine Nat.mul_le_mul_left 2 ?_
    rw [this]
    simp
  unfold shared
  omega

/-- **The mean overlap.** The sum over all staircases of the number of steps shared with a fixed
one. -/
theorem shared_sum (hR : 4 * 2^J ≤ R) (S U : ℕ) :
    ∑ T ∈ range (2^J), ∑ V ∈ range (2^J), shared R (height J R S U) (height J R T V) ≤
      2^J * R + 2^J * (2^J * (4*J)) := by
  have a : ∑ T ∈ range (2^J), ∑ V ∈ range (2^J),
      ((range R).filter fun c => height J R S U c = height J R T V c).card ≤
        2^J * (R + 2 * (J * 2^J)) := by
    calc _ = ∑ V ∈ range (2^J), ∑ c ∈ range R,
          ((range (2^J)).filter fun T => height J R S U c = height J R T V c).card := by
          simp only [card_filter]
          rw [sum_comm]
          exact sum_congr rfl fun V _ => sum_comm
      _ ≤ ∑ _V ∈ range (2^J), ∑ c ∈ range R, 2^(J - level J R c) :=
          sum_le_sum fun V _ => sum_le_sum fun c hc =>
            count_height (min_le_left _ _) (level_spec (mem_range.mp hc)) V _
      _ ≤ _ := by
          rw [sum_const,card_range,smul_eq_mul]
          exact Nat.mul_le_mul_left _ (level_sum J R)
  let G (c : ℕ) : ℕ :=
    ((range (2^J)).filter fun V => ∃ k < J, place V k = c ∨ place V k + c = R).card
  have b : ∑ T ∈ range (2^J), ∑ V ∈ range (2^J), ∑ c ∈ range R,
      (if height J R T V c ≠ height J R T V (c+1) then
        (span (height J R S U c) (height J R S U (c+1))).card else 0) ≤
          2^J * (2 * (J * 2^J)) := by
    have s (T : ℕ) : ∑ V ∈ range (2^J), ∑ c ∈ range R,
        (if height J R T V c ≠ height J R T V (c+1) then
          (span (height J R S U c) (height J R S U (c+1))).card else 0) ≤ 2 * (J * 2^J) := by
      calc _ = ∑ c ∈ range R, (span (height J R S U c) (height J R S U (c+1))).card *
            ((range (2^J)).filter fun V =>
              height J R T V c ≠ height J R T V (c+1)).card := by
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
        _ ≤ ∑ c ∈ range R, ∑ i ∈ range J, 2^i * ((if place U i = c+1 then 1 else 0) +
              if place U i + (c+1) = R then 1 else 0) * G (c+1) := by
            refine sum_le_sum fun c _ => ?_
            rw [← sum_mul]
            refine Nat.mul_le_mul (jump_le S U c) (card_le_card fun V hV => ?_)
            have ⟨x,y⟩ := mem_filter.mp hV
            exact mem_filter.mpr ⟨x,jump_at y⟩
        _ ≤ ∑ i ∈ range J, 2 * 2^J := by
            rw [sum_comm]
            refine sum_le_sum fun i hi => ?_
            have hi := mem_range.mp hi
            have p : 2^i * 2^(J-i) = 2^J := by rw [← pow_add,Nat.add_sub_cancel' hi.le]
            have t : ∀ c ∈ range R, 2^i * ((if place U i = c+1 then 1 else 0) +
                if place U i + (c+1) = R then 1 else 0) * G (c+1) ≤
                  2^J * (if place U i = c+1 then 1 else 0) +
                    2^J * if place U i + (c+1) = R then 1 else 0 := by
              intro c _
              have top := place_top (U := U) hi
              by_cases q : place U i = c+1
              · have n : place U i + (c+1) ≠ R := by omega
                rw [ite_eq_left q,ite_eq_right n]
                have g := Nat.mul_le_mul_left (2^i) (count_jump hR U hi (Or.inl q))
                rw [p] at g
                simpa [G] using g
              by_cases q' : place U i + (c+1) = R
              · rw [ite_eq_right q,ite_eq_left q']
                have g := Nat.mul_le_mul_left (2^i) (count_jump hR U hi (Or.inr q'))
                rw [p] at g
                simpa [G] using g
              simp [q,q']
            refine (sum_le_sum t).trans ?_
            rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter,two_mul]
            refine Nat.add_le_add ?_ ?_ <;>
            · refine (Nat.mul_le_mul_left _ (card_le_one.mpr fun x hx y hy => ?_)).trans_eq
                (mul_one _)
              have := (mem_filter.mp hx).2
              have := (mem_filter.mp hy).2
              omega
        _ = _ := by
            rw [sum_const,card_range,smul_eq_mul]
            ring
    refine (sum_le_sum fun T _ => s T).trans_eq ?_
    rw [sum_const,card_range,smul_eq_mul]
  simp only [shared,sum_add_distrib]
  refine (Nat.add_le_add a b).trans_eq ?_
  ring

/-! ## Pieces of constant height -/

/-- The end points of the pieces of constant height. -/
def mark (J R U i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ J then place U (i-1) else if i ≤ 2*J then R - place U (2*J-i) else R

/-- The number of digits used in the piece i. -/
def rank (J i : ℕ) : ℕ := min i (2*J-i)

theorem mark_zero (J R U : ℕ) : mark J R U 0 = 0 := rfl

theorem mark_end (J R U : ℕ) : mark J R U (2*J+1) = R := by
  unfold mark
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem place_le (U : ℕ) {i k : ℕ} (h : i ≤ k) : place U i ≤ place U k := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (place_mono U h).le

theorem mark_visible (hR : 4 * 2^J ≤ R) (U : ℕ) {i c k : ℕ} (hi : i ≤ 2*J)
    (h : mark J R U i ≤ c) (h' : c < mark J R U (i+1)) (hk : k < J) :
    (place U k ≤ c ∧ place U k + c < R) ↔ k < rank J i := by
  have top := place_top (U := U) hk
  unfold mark at h h'
  unfold rank
  rw [ite_eq_right (by omega)] at h'
  simp only [Nat.add_sub_cancel] at h'
  by_cases a : i + 1 ≤ J
  · rw [ite_eq_left a] at h'
    have t := place_top (U := U) (show i < J by omega)
    by_cases b : k < i
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)] at h
      have := place_le U (show k ≤ i-1 by omega)
      omega
    have := place_le U (show i ≤ k by omega)
    omega
  rw [ite_eq_right a] at h'
  by_cases b : i = J
  · subst b
    by_cases z : i = 0
    · omega
    rw [ite_eq_right z,ite_eq_left le_rfl] at h
    rw [ite_eq_left (by omega),show 2*i-(i+1) = i-1 by omega] at h'
    have := place_le U (show k ≤ i-1 by omega)
    omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi] at h
  have t := place_top (U := U) (show 2*J-i < J by omega)
  by_cases e : k < 2*J-i
  · rw [ite_eq_left (by omega)] at h'
    have := place_le U (show k ≤ 2*J-(i+1) by omega)
    omega
  have := place_le U (show 2*J-i ≤ k by omega)
  omega

/-- On the piece i the height is constant. -/
theorem height_level (hR : 4 * 2^J ≤ R) (S U : ℕ) {i c : ℕ} (hi : i ≤ 2*J)
    (h : mark J R U i ≤ c) (h' : c < mark J R U (i+1)) :
    height J R S U c = S % 2^(rank J i) := by
  have r : rank J i ≤ J := by unfold rank; omega
  rw [← digit_sum,height]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  rw [mem_filter,mem_range,mem_range]
  constructor
  · rintro ⟨a,b⟩
    exact (mark_visible hR U hi h h' a).mp b
  intro a
  exact ⟨a.trans_le r,(mark_visible hR U hi h h' (a.trans_le r)).mpr a⟩

theorem mark_mono (hR : 4 * 2^J ≤ R) (U : ℕ) {i : ℕ} (hi : i ≤ 2*J) :
    mark J R U i ≤ mark J R U (i+1) := by
  unfold mark
  rw [ite_eq_right (show i+1 ≠ 0 by omega)]
  simp only [Nat.add_sub_cancel]
  by_cases z : i = 0
  · rw [ite_eq_left z]; exact Nat.zero_le _
  rw [ite_eq_right z]
  by_cases a : i + 1 ≤ J
  · rw [ite_eq_left (by omega),ite_eq_left a]
    exact place_le U (by omega)
  rw [ite_eq_right a]
  by_cases b : i = J
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    have := place_top (U := U) (show i-1 < J by omega)
    have := place_top (U := U) (show 2*J-(i+1) < J by omega)
    omega
  rw [ite_eq_right (by omega),ite_eq_left hi]
  split_ifs with c
  · have := place_le U (show 2*J-(i+1) ≤ 2*J-i by omega)
    omega
  exact Nat.sub_le _ _

/-- Away from the middle the piece with n digits has length at most 2^(n+1). -/
theorem mark_length (hR : 4 * 2^J ≤ R) (U : ℕ) {i : ℕ} (hi : i ≤ 2*J) (ne : i ≠ J) :
    mark J R U (i+1) - mark J R U i ≤ 2^(rank J i + 1) := by
  unfold mark rank
  rw [ite_eq_right (show i+1 ≠ 0 by omega)]
  simp only [Nat.add_sub_cancel]
  by_cases a : i + 1 ≤ J
  · rw [ite_eq_left a,min_eq_left (by omega)]
    exact (Nat.sub_le _ _).trans (place_lt U i).le
  rw [ite_eq_right a,ite_eq_right (show ¬ i = 0 by omega),ite_eq_right (show ¬ i ≤ J by omega),ite_eq_left hi,
    min_eq_right (show 2*J-i ≤ i by omega)]
  have t := place_top (U := U) (show 2*J-i < J by omega)
  have p := place_lt U (2*J-i)
  split_ifs <;> omega

theorem mark_le (hR : 4 * 2^J ≤ R) (U : ℕ) (i : ℕ) : mark J R U i ≤ R := by
  unfold mark
  split_ifs with a b c
  · exact Nat.zero_le _
  · have := place_top (U := U) (show i-1 < J by omega)
    omega
  · exact Nat.sub_le _ _
  exact le_rfl

end Theory.WilsonStairs
