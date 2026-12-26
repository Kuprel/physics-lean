import math.WilsonStairs

/-!
# Random staircases in two transverse directions

A route over the columns 0, …, R now has a height in one transverse direction and a depth in
another. The height is the one of `math.WilsonStairs` with 2K digits, so it is at most 4^K. The
depth uses K digits of a second number V. Its digit k becomes visible together with the digit 2k
of the height. So near the ends, where the height is about h, the depth is about √h.

Two such routes meet much less often than two staircases in a plane: if 16·4^K ≤ R, then the mean
number of common links of a fixed route with a random one is at most R/8^K + 84 (`common_sum`).
There is no term which grows with K.
-/

set_option autoImplicit false

namespace Theory.WilsonDepth
open Finset Theory.WilsonStairs

/-- The depth of the route in the column c. -/
def depth (K R V U c : ℕ) : ℕ :=
  ∑ k ∈ range K, if place U (2*k) ≤ c ∧ place U (2*k) + c < R then digit V k else 0

variable {K R : ℕ}

theorem depth_zero (V U : ℕ) : depth K R V U 0 = 0 := by
  refine sum_eq_zero fun k _ => ite_eq_right fun h => ?_
  have := place_ge U (2*k)
  have : 0 < 2^(2*k) := by positivity
  omega

theorem depth_end (V U : ℕ) : depth K R V U R = 0 :=
  sum_eq_zero fun k _ => ite_eq_right fun h => by omega

/-- The digits with number less than m are visible in the depth. -/
theorem depth_mod {m c : ℕ} (hm : m ≤ K)
    (h : ∀ k < m, 2^(2*k+1) ≤ c+1 ∧ 2^(2*k+1) + c ≤ R) (V U : ℕ) :
    depth K R V U c % 2^m = V % 2^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [depth,sum_range_add]
  have a : ∑ k ∈ range m, (if place U (2*k) ≤ c ∧ place U (2*k) + c < R then digit V k else 0) =
      V % 2^m := by
    rw [← digit_sum]
    refine sum_congr rfl fun k hk => ite_eq_left ?_
    have := h k (mem_range.mp hk)
    have := place_lt U (2*k)
    omega
  have b : 2^m ∣ ∑ k ∈ range n,
      (if place U (2*(m+k)) ≤ c ∧ place U (2*(m+k)) + c < R then digit V (m+k) else 0) := by
    refine dvd_sum fun k _ => ?_
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow 2 (Nat.le_add_right m k)) _
    exact dvd_zero _
  rw [a,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp b,add_zero,Nat.mod_mod,Nat.mod_mod]

theorem count_depth {m c : ℕ} (hm : m ≤ K)
    (h : ∀ k < m, 2^(2*k+1) ≤ c+1 ∧ 2^(2*k+1) + c ≤ R) (U a : ℕ) :
    ((range (2^K)).filter fun V => a = depth K R V U c).card ≤ 2^(K-m) := by
  refine le_trans (card_le_card fun V hV => ?_) (count_mod hm (a % 2^m))
  have ⟨p,q⟩ := mem_filter.mp hV
  exact mem_filter.mpr ⟨p,by rw [q,depth_mod hm h]⟩

/-- On the piece i the depth is constant. -/
theorem depth_level (hR : 4 * 2^(2*K) ≤ R) (V U : ℕ) {i c : ℕ} (hi : i ≤ 2*(2*K))
    (h : mark (2*K) R U i ≤ c) (h' : c < mark (2*K) R U (i+1)) :
    depth K R V U c = V % 2^((rank (2*K) i + 1)/2) := by
  have r : rank (2*K) i ≤ 2*K := by unfold rank; omega
  rw [← digit_sum,depth,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  rw [mem_filter,mem_range,mem_range]
  constructor
  · rintro ⟨a,b⟩
    have := (mark_visible hR U hi h h' (show 2*k < 2*K by omega)).mp b
    omega
  intro a
  exact ⟨by omega,(mark_visible hR U hi h h' (show 2*k < 2*K by omega)).mpr (by omega)⟩

/-! ## The size of one step -/

theorem place_inv {U i k : ℕ} (h : place U i < place U k) : i < k := by
  by_contra c
  have := place_le U (not_lt.mp c)
  omega

theorem place_inv' {U i k : ℕ} (h : place U i ≤ place U k) : i ≤ k := by
  by_contra c
  have := place_mono U (not_le.mp c)
  omega

theorem two_sum (m : ℕ) : ∑ i ∈ range m, 2^i ≤ 2^m := by
  have := Nat.geomSum_eq (le_refl 2) m
  rw [this]
  simp

theorem height_small {J R m c : ℕ} (S U : ℕ)
    (h : ∀ k, place U k ≤ c ∧ place U k + c < R → k < m) : height J R S U c ≤ 2^m := by
  rw [height,← sum_filter]
  refine le_trans (sum_le_sum fun k _ => digit_le S k) (le_trans ?_ (two_sum m))
  exact sum_le_sum_of_subset fun k hk => mem_range.mpr (h k (mem_filter.mp hk).2)

/-- The step number i is at the end of the column c. -/
def Steps (R U i c : ℕ) : Prop := place U i = c+1 ∨ place U i + (c+1) = R

instance (R U i c : ℕ) : Decidable (Steps R U i c) := by unfold Steps; infer_instance

/-- The heights on both sides of the step number i. -/
theorem load {J i c : ℕ} (S U : ℕ) (h : Steps R U i c) :
    height J R S U c + height J R S U (c+1) ≤ 3 * 2^i := by
  have e : 2^(i+1) = 2 * 2^i := by rw [pow_succ,mul_comm]
  rcases h with h | h
  · have a : height J R S U c ≤ 2^i := height_small S U fun k hk => place_inv (U := U) (by omega)
    have b : height J R S U (c+1) ≤ 2^(i+1) :=
      height_small S U fun k hk => Nat.lt_succ_of_le (place_inv' (U := U) (by omega))
    omega
  have a : height J R S U c ≤ 2^(i+1) :=
    height_small S U fun k hk => Nat.lt_succ_of_le (place_inv' (U := U) (by omega))
  have b : height J R S U (c+1) ≤ 2^i := height_small S U fun k hk => place_inv (U := U) (by omega)
  omega

/-- The change of the depth at the step number i. -/
theorem depth_jump (hR : 4 * 2^(2*K) ≤ R) {i c : ℕ} (hi : i < 2*K) (V U : ℕ)
    (h : Steps R U i c) :
    (span (depth K R V U c) (depth K R V U (c+1))).card ≤ 2^(i/2) := by
  have top := place_top (U := U) hi
  have key (k : ℕ) (hk : k < K) (ne : k ≠ i/2) :
      (place U (2*k) ≤ c ∧ place U (2*k) + c < R) ↔
        (place U (2*k) ≤ c+1 ∧ place U (2*k) + (c+1) < R) := by
    have t := place_top (U := U) (show 2*k < 2*K by omega)
    have n : place U (2*k) ≠ place U i := by
      intro e
      have a := place_inv' e.le
      have b := place_inv' e.ge
      omega
    unfold Steps at h
    omega
  have one : ∑ k ∈ range K, (if k = i/2 then 2^(i/2) else 0) ≤ 2^(i/2) := by
    have : 0 < 2^(i/2) := by positivity
    rw [sum_ite_eq']
    split_ifs <;> omega
  apply span_card_le
  · refine le_trans ?_ (Nat.add_le_add_left one _)
    rw [depth,depth,← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.mp hk
    have d := digit_le V k
    by_cases ne : k = i/2
    · rw [ite_eq_left ne,← ne]
      split_ifs <;> omega
    rw [if_congr (key k hk ne) rfl rfl]
    exact Nat.le_add_right _ _
  refine le_trans ?_ (Nat.add_le_add_left one _)
  rw [depth,depth,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have d := digit_le V k
  by_cases ne : k = i/2
  · rw [ite_eq_left ne,← ne]
    split_ifs <;> omega
  rw [if_congr (key k hk ne) rfl rfl]
  exact Nat.le_add_right _ _

/-! ## Common links -/

/-- The height or the depth changes at the end of the column c. -/
def Moves (y z : ℕ → ℕ) (c : ℕ) : Prop := y c ≠ y (c+1) ∨ z c ≠ z (c+1)

instance (y z : ℕ → ℕ) (c : ℕ) : Decidable (Moves y z c) := by unfold Moves; infer_instance

/-- One of the depths of the first route agrees with one of the depths of the second route. -/
def Meets (z z' : ℕ → ℕ) (c : ℕ) : Prop :=
  z c = z' c ∨ z c = z' (c+1) ∨ z (c+1) = z' c ∨ z (c+1) = z' (c+1)

instance (z z' : ℕ → ℕ) (c : ℕ) : Decidable (Meets z z' c) := by unfold Meets; infer_instance

/-- A bound for the number of common links of two routes. -/
def both (R : ℕ) (y z y' z' : ℕ → ℕ) : ℕ :=
  ((range R).filter fun c => y c = y' c ∧ z c = z' c).card +
    ∑ c ∈ range R, if Moves y z c ∧ Moves y' z' c then
      (if Meets z z' c then y c + y (c+1) else 0) + (span (z c) (z (c+1))).card else 0

theorem moves_at {S U V c : ℕ} (h : Moves (height (2*K) R S U) (depth K R V U) c) :
    ∃ i < 2*K, Steps R U i c := by
  rcases h with h | h
  · exact jump_at h
  by_contra! k
  refine h (sum_congr rfl fun i hi => ?_)
  have := k (2*i) (by have := mem_range.mp hi; omega)
  refine if_congr ?_ rfl rfl
  unfold Steps at this
  omega

theorem steps_once (R U i : ℕ) : ∑ c ∈ range R, (if Steps R U i c then 1 else 0) ≤ 2 := by
  have a : ∀ c ∈ range R, (if Steps R U i c then 1 else 0) ≤
      (if c = place U i - 1 then 1 else 0) + (if c = R - place U i - 1 then 1 else 0) := by
    intro c _
    by_cases h : Steps R U i c
    · rw [ite_eq_left h]
      rcases h with h | h
      · rw [ite_eq_left (show c = place U i - 1 by omega)]
        exact Nat.le_add_right _ _
      rw [ite_eq_left (show c = R - place U i - 1 by omega)]
      exact Nat.le_add_left _ _
    rw [ite_eq_right h]
    exact Nat.zero_le _
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  split_ifs <;> omega

/-- A sum over the columns in which the route moves. -/
theorem moves_sum {S U V : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < 2*K, ∀ c, Steps R U i c → f c ≤ g i) :
    ∑ c ∈ range R, (if Moves (height (2*K) R S U) (depth K R V U) c then f c else 0) ≤
      ∑ i ∈ range (2*K), 2 * g i := by
  calc _ ≤ ∑ c ∈ range R, ∑ i ∈ range (2*K), (if Steps R U i c then 1 else 0) * g i := by
        refine sum_le_sum fun c _ => ?_
        split_ifs with m
        · obtain ⟨i,hi,s⟩ := moves_at m
          refine (h i hi c s).trans ?_
          refine le_trans ?_ (single_le_sum (f := fun i => (if Steps R U i c then 1 else 0) * g i)
            (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
          simp [s]
        exact Nat.zero_le _
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_mul]
        exact Nat.mul_le_mul_right _ (steps_once R U i)

theorem both_le (hR : 16 * 2^(2*K) ≤ R) (S U V : ℕ) (y z : ℕ → ℕ) :
    both R (height (2*K) R S U) (depth K R V U) y z ≤ 2*R := by
  have a : ((range R).filter fun c => height (2*K) R S U c = y c ∧ depth K R V U c = z c).card ≤ R :=
    (card_filter_le _ _).trans_eq (card_range R)
  have b := moves_sum (K := K) (R := R) (S := S) (U := U) (V := V)
    (f := fun c => height (2*K) R S U c + height (2*K) R S U (c+1) +
      (span (depth K R V U c) (depth K R V U (c+1))).card) (g := fun i => 4 * 2^i)
    fun i hi c s => by
      have p := load (J := 2*K) S U s
      have q := depth_jump (by omega) hi V U s
      have r : 2^(i/2) ≤ 2^i := Nat.pow_le_pow_right two_pos (by omega)
      omega
  have c : ∑ i ∈ range (2*K), 2 * (4 * 2^i) ≤ 8 * 2^(2*K) := by
    simp only [← mul_assoc]
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (two_sum _)
  have d : (∑ c ∈ range R, if Moves (height (2*K) R S U) (depth K R V U) c ∧ Moves y z c then
      (if Meets (depth K R V U) z c then height (2*K) R S U c + height (2*K) R S U (c+1) else 0) +
        (span (depth K R V U c) (depth K R V U (c+1))).card else 0) ≤
      ∑ c ∈ range R, if Moves (height (2*K) R S U) (depth K R V U) c then
        height (2*K) R S U c + height (2*K) R S U (c+1) +
          (span (depth K R V U c) (depth K R V U (c+1))).card else 0 := by
    refine sum_le_sum fun c _ => ?_
    split_ifs <;> simp_all
  unfold both
  omega

/-! ## Sums over the scales -/

theorem half_sum (K : ℕ) : ∑ i ∈ range (2*K), 2^(K-(i+1)/2) ≤ 3 * 2^K := by
  suffices h : ∑ i ∈ range (2*K), 2^(K-(i+1)/2) + 3 = 3 * 2^K by omega
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1) = 2*K+1+1 by ring,sum_range_succ,sum_range_succ]
    have a : ∑ i ∈ range (2*K), 2^(K+1-(i+1)/2) = 2 * ∑ i ∈ range (2*K), 2^(K-(i+1)/2) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [← pow_succ']
      congr 1
      omega
    rw [a,show K+1-(2*K+1)/2 = 1 by omega,show K+1-(2*K+1+1)/2 = 0 by omega,pow_succ]
    omega

theorem column_sum (F : ℕ → ℕ) (k : ℕ) :
    ∑ c ∈ range (2^k - 1), F (Nat.log 2 (c+1)) = ∑ i ∈ range k, 2^i * F i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2^(k+1) - 1 = (2^k - 1) + 2^k := by
      have : 0 < 2^k := by positivity
      rw [pow_succ]
      omega
    rw [e,sum_range_add,ih,sum_range_succ]
    congr 1
    have l : ∀ c ∈ range (2^k), F (Nat.log 2 (2^k - 1 + c + 1)) = F k := by
      intro c hc
      have hc := mem_range.mp hc
      have p : 0 < 2^k := by positivity
      rw [show 2^k - 1 + c + 1 = 2^k + c by omega,
        Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by rw [pow_succ]; omega)]
    rw [sum_congr rfl l,sum_const,card_range,smul_eq_mul]

/-- The number of heights and depths which are still free at the level i. -/
def free (K i : ℕ) : ℕ := 2^(2*K-i) * 2^(K-(i+1)/2)

theorem free_top (K : ℕ) : free K (2*K) = 1 := by
  unfold free
  rw [show K-(2*K+1)/2 = 0 by omega]
  simp

theorem free_sum (K R : ℕ) :
    ∑ c ∈ range R, free K (level (2*K) R c) ≤ R + 6 * (2^(2*K) * 2^K) := by
  let r (c : ℕ) : ℕ := if c+1 < 2^(2*K) then free K (Nat.log 2 (c+1)) else 0
  have total : ∑ c ∈ range R, r c ≤ 3 * (2^(2*K) * 2^K) := by
    have a : ∑ c ∈ range R, r c ≤ ∑ c ∈ range (2^(2*K) - 1), free K (Nat.log 2 (c+1)) := by
      simp only [r,← sum_filter]
      refine sum_le_sum_of_subset fun c hc => ?_
      have := (mem_filter.mp hc).2
      exact mem_range.mpr (by omega)
    refine a.trans ?_
    rw [column_sum]
    have b : ∀ i ∈ range (2*K), 2^i * free K i = 2^(2*K) * 2^(K-(i+1)/2) := by
      intro i hi
      have := mem_range.mp hi
      rw [free,← mul_assoc,← pow_add,Nat.add_sub_cancel' this.le]
    rw [sum_congr rfl b,← mul_sum]
    have := Nat.mul_le_mul_left (2^(2*K)) (half_sum K)
    linarith only [this]
  have a : ∀ c ∈ range R, free K (level (2*K) R c) ≤ 1 + (r c + r (R-1-c)) := by
    intro c _
    unfold level
    rcases le_total (2*K) (Nat.log 2 (min c (R-1-c) + 1)) with h | h
    · rw [min_eq_left h,free_top]
      omega
    rw [min_eq_right h]
    rcases h.eq_or_lt with h | h
    · rw [h,free_top]
      omega
    have p : min c (R-1-c) + 1 < 2^(2*K) := Nat.lt_pow_of_log_lt one_lt_two h
    rcases min_choice c (R-1-c) with q | q <;> rw [q] at p ⊢
    · have : r c = free K (Nat.log 2 (c+1)) := ite_eq_left p
      omega
    have : r (R-1-c) = free K (Nat.log 2 (R-1-c+1)) := ite_eq_left p
    omega
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_range_reflect r R]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  omega

/-! ## The mean number of common links -/

/-- The common links along the columns. -/
theorem along_sum (y z : ℕ → ℕ) :
    ∑ S ∈ range (2^(2*K)), ∑ U ∈ range (2^(2*K)), ∑ V ∈ range (2^K),
      ((range R).filter fun c => y c = height (2*K) R S U c ∧ z c = depth K R V U c).card ≤
        2^(2*K) * (R + 6 * (2^(2*K) * 2^K)) := by
  calc _ = ∑ U ∈ range (2^(2*K)), ∑ c ∈ range R,
        ((range (2^(2*K))).filter fun S => y c = height (2*K) R S U c).card *
          ((range (2^K)).filter fun V => z c = depth K R V U c).card := by
        rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        simp only [card_filter]
        rw [sum_congr rfl fun S _ => sum_comm,sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_mul_sum]
        refine sum_congr rfl fun S _ => sum_congr rfl fun V _ => ?_
        split_ifs <;> simp_all
    _ ≤ ∑ _U ∈ range (2^(2*K)), ∑ c ∈ range R, free K (level (2*K) R c) := by
        refine sum_le_sum fun U _ => sum_le_sum fun c hc => ?_
        have l := level_spec (J := 2*K) (mem_range.mp hc)
        have m : level (2*K) R c ≤ 2*K := min_le_left _ _
        refine Nat.mul_le_mul (count_height m l U _) (count_depth (by omega) (fun k hk => ?_) U _)
        exact l (2*k) (by omega)
    _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul]
        exact Nat.mul_le_mul_left _ (free_sum K R)

/-- The routes whose depth agrees with a given one next to the step number i. -/
theorem count_meets (hR : 4 * 2^(2*K) ≤ R) {i c U : ℕ} (hi : i < 2*K) (h : Steps R U i c)
    (z : ℕ → ℕ) (U' : ℕ) :
    ((range (2^K)).filter fun V => Meets z (depth K R V U') c).card ≤ 4 * 2^(K-(i+1)/2) := by
  have top := place_top (U := U) hi
  have low := place_ge U i
  have p (k : ℕ) (hk : k < (i+1)/2) : 2^(2*k+1) ≤ 2^i := Nat.pow_le_pow_right two_pos (by omega)
  have m : (i+1)/2 ≤ K := by omega
  have a (b : ℕ) := count_depth (R := R) (c := c) m (fun k hk => by
    have := p k hk
    unfold Steps at h
    omega) U' b
  have a' (b : ℕ) := count_depth (R := R) (c := c+1) m (fun k hk => by
    have := p k hk
    unfold Steps at h
    omega) U' b
  have s : ((range (2^K)).filter fun V => Meets z (depth K R V U') c) ⊆
      (((range (2^K)).filter fun V => z c = depth K R V U' c) ∪
        ((range (2^K)).filter fun V => z c = depth K R V U' (c+1))) ∪
      (((range (2^K)).filter fun V => z (c+1) = depth K R V U' c) ∪
        ((range (2^K)).filter fun V => z (c+1) = depth K R V U' (c+1))) := by
    intro V hV
    obtain ⟨m,q⟩ := mem_filter.mp hV
    simp only [mem_union,mem_filter,m,true_and]
    rcases q with q | q | q | q <;> simp [q]
  refine (card_le_card s).trans ((card_union_le _ _).trans ?_)
  have u := card_union_le ((range (2^K)).filter fun V => z c = depth K R V U' c)
    ((range (2^K)).filter fun V => z c = depth K R V U' (c+1))
  have v := card_union_le ((range (2^K)).filter fun V => z (c+1) = depth K R V U' c)
    ((range (2^K)).filter fun V => z (c+1) = depth K R V U' (c+1))
  have := a (z c)
  have := a (z (c+1))
  have := a' (z c)
  have := a' (z (c+1))
  omega

/-- The common links across the columns. -/
theorem across_sum (hR : 4 * 2^(2*K) ≤ R) (S U V S' : ℕ) :
    ∑ U' ∈ range (2^(2*K)), ∑ V' ∈ range (2^K), ∑ c ∈ range R,
      (if Moves (height (2*K) R S U) (depth K R V U) c ∧
          Moves (height (2*K) R S' U') (depth K R V' U') c then
        (if Meets (depth K R V U) (depth K R V' U') c then
          height (2*K) R S U c + height (2*K) R S U (c+1) else 0) +
            (span (depth K R V U c) (depth K R V U (c+1))).card else 0) ≤
      78 * (2^(2*K) * 2^K) := by
  let y := height (2*K) R S U
  let z := depth K R V U
  let A (c : ℕ) := (range (2^(2*K))).filter fun U' => ∃ k < 2*K, Steps R U' k c
  let f (c : ℕ) : ℕ := ∑ U' ∈ A c, ∑ V' ∈ range (2^K),
    ((if Meets z (depth K R V' U') c then y c + y (c+1) else 0) + (span (z c) (z (c+1))).card)
  have e : ∑ U' ∈ range (2^(2*K)), ∑ V' ∈ range (2^K), ∑ c ∈ range R,
      (if Moves y z c ∧ Moves (height (2*K) R S' U') (depth K R V' U') c then
        (if Meets z (depth K R V' U') c then y c + y (c+1) else 0) +
          (span (z c) (z (c+1))).card else 0) ≤
      ∑ c ∈ range R, if Moves y z c then f c else 0 := by
    rw [sum_congr rfl fun U' _ => sum_comm,sum_comm]
    refine sum_le_sum fun c _ => ?_
    by_cases m : Moves y z c
    · simp only [m,true_and,ite_true,f,A]
      rw [sum_filter]
      refine sum_le_sum fun U' _ => ?_
      by_cases q : ∃ k < 2*K, Steps R U' k c
      · rw [ite_eq_left q]
        refine sum_le_sum fun V' _ => ?_
        split_ifs <;> omega
      rw [ite_eq_right q]
      refine (sum_eq_zero fun V' _ => ite_eq_right fun w => q (moves_at w)).le
    simp [m]
  refine e.trans ((moves_sum (g := fun i => 13 * (2^(2*K) * 2^(K-(i+1)/2))) ?_).trans ?_)
  · intro i hi c s
    have a1 : (A c).card ≤ 2^(2*K-i) := count_jump hR U hi s
    have a2 : y c + y (c+1) ≤ 3 * 2^i := load S U s
    have a3 : (span (z c) (z (c+1))).card ≤ 2^(i/2) := depth_jump hR hi V U s
    have a4 (U' : ℕ) : ∑ V' ∈ range (2^K), ((if Meets z (depth K R V' U') c then y c + y (c+1) else 0)
        + (span (z c) (z (c+1))).card) ≤
          4 * 2^(K-(i+1)/2) * (3 * 2^i) + 2^K * 2^(i/2) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (count_meets hR hi s z U') a2)
        (Nat.mul_le_mul_left _ a3)
    have p1 : 2^(2*K-i) * 2^i = 2^(2*K) := by rw [← pow_add,Nat.sub_add_cancel hi.le]
    have p2 : 2^(2*K-i) * (2^K * 2^(i/2)) = 2^(2*K) * 2^(K-(i+1)/2) := by
      rw [← pow_add,← pow_add,← pow_add]
      congr 1
      omega
    calc f c ≤ ∑ _U' ∈ A c, (4 * 2^(K-(i+1)/2) * (3 * 2^i) + 2^K * 2^(i/2)) :=
          sum_le_sum fun U' _ => a4 U'
      _ ≤ 2^(2*K-i) * (4 * 2^(K-(i+1)/2) * (3 * 2^i) + 2^K * 2^(i/2)) := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ a1
      _ = 12 * ((2^(2*K-i) * 2^i) * 2^(K-(i+1)/2)) + 2^(2*K-i) * (2^K * 2^(i/2)) := by ring
      _ = _ := by rw [p1,p2]; ring
  have h := Nat.mul_le_mul_left (26 * 2^(2*K)) (half_sum K)
  rw [mul_sum] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h.trans_eq ?_)
  · ring
  ring

/-- **The mean number of common links.** The sum runs over all routes of the family. -/
theorem common_sum (hR : 4 * 2^(2*K) ≤ R) (S U V : ℕ) :
    ∑ S' ∈ range (2^(2*K)), ∑ U' ∈ range (2^(2*K)), ∑ V' ∈ range (2^K),
      both R (height (2*K) R S U) (depth K R V U) (height (2*K) R S' U') (depth K R V' U') ≤
        2^(2*K) * (R + 84 * (2^(2*K) * 2^K)) := by
  simp only [both,sum_add_distrib]
  have a := along_sum (K := K) (R := R) (height (2*K) R S U) (depth K R V U)
  have b : ∑ S' ∈ range (2^(2*K)), ∑ U' ∈ range (2^(2*K)), ∑ V' ∈ range (2^K), ∑ c ∈ range R,
      (if Moves (height (2*K) R S U) (depth K R V U) c ∧
          Moves (height (2*K) R S' U') (depth K R V' U') c then
        (if Meets (depth K R V U) (depth K R V' U') c then
          height (2*K) R S U c + height (2*K) R S U (c+1) else 0) +
            (span (depth K R V U c) (depth K R V U (c+1))).card else 0) ≤
      2^(2*K) * (78 * (2^(2*K) * 2^K)) := by
    refine (sum_le_sum fun S' _ => across_sum hR S U V S').trans_eq ?_
    rw [sum_const,card_range,smul_eq_mul]
  refine (Nat.add_le_add a b).trans_eq ?_
  ring

end Theory.WilsonDepth
