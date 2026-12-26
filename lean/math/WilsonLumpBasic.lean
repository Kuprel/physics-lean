import math.WilsonLump
/-!
# A change near one site: gauge and translations

A change of gauge which is nearly constant near p preserves a `Lump` (`Lump.regauge`), and so does a translation
(`Lump.shift`). The bounds for single links follow from the bounds for the sums.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {A : Finset Axis} {p : Axis → ℤ}
  {u v w : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ} {n ρ s : ℕ → ℝ}

namespace Lump

theorem n0 (h : Lump A p u v w K r n ρ s) (q : ℕ) : 0 ≤ n q :=
  (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (level_nonneg q _)).trans (h.first q)

theorem ρ0 (h : Lump A p u v w K r n ρ s) (q : ℕ) : 0 ≤ ρ q :=
  (sum_nonneg fun _ _ => add_nonneg (level_nonneg q _) (level_nonneg q _)).trans (h.rest q)

theorem s0 (h : Lump A p u v w K r n ρ s) (q : ℕ) : 0 ≤ s q :=
  (sum_nonneg fun _ _ => level_nonneg q _).trans (h.second q)

omit [Nonempty N] in
theorem mono (h : Lump A p u v w K r n ρ s) {n' ρ' s' : ℕ → ℝ} (hn : ∀ q, n q ≤ n' q) (hρ : ∀ q, ρ q ≤ ρ' q)
    (hs : ∀ q, s q ≤ s' q) : Lump A p u v w K r n' ρ' s' :=
  ⟨h.skew,h.out,fun q => (h.first q).trans (hn q),fun q => (h.rest q).trans (hρ q),fun q => (h.second q).trans (hs q)⟩

theorem first_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) : |r e| * level q K ≤ n q := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => |r e| * level q K) (fun _ _ => mul_nonneg (abs_nonneg _) (level_nonneg q _))
      k).trans (h.first q)
  · rw [(h.out e he k).2.2,abs_zero,zero_mul]
    exact h.n0 q

theorem rest_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) :
    level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) +
      level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K) ≤ ρ q := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) +
      level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K))
        (fun _ _ => add_nonneg (level_nonneg q _) (level_nonneg q _)) k).trans (h.rest q)
  · obtain ⟨a,b,c⟩ := h.out e he k
    rw [a,b,c,zero_smul,sub_self,sub_zero,add_zero,level_zero,add_zero]
    exact h.ρ0 q

theorem second_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) :
    level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)) ≤ s q := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) -
      (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K))) (fun _ _ => level_nonneg q _) k).trans (h.second q)
  · obtain ⟨a,b,c⟩ := h.out e he k
    rw [a,b,c,zero_smul,mul_zero,sub_zero,two_smul,sub_self,level_zero]
    exact h.s0 q

/-- The first differences. -/
theorem up_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) :
    level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ)) ≤ n q + ρ q := by
  have a := (level_smul q K (r e)).trans (h.first_le q he)
  have b := h.rest_le q he
  have c := level_nonneg q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K)
  have d := level_add q (r e • K) ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K)
  rw [add_sub_cancel] at d
  linarith only [a,b,c,d]

theorem down_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) :
    level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ)) ≤ n q + ρ q := by
  have a := (level_smul q K (r e)).trans (h.first_le q he)
  have b := h.rest_le q he
  have c := level_nonneg q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K)
  have d := level_sub q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K) (r e • K)
  rw [add_sub_cancel_right] at d
  linarith only [a,b,c,d]

/-- The second difference. -/
theorem bend_le (h : Lump A p u v w K r n ρ s) (q : ℕ) {e : Cell} (he : e.2 ∈ A) :
    level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ)) ≤ n (q+1)^2 + s q := by
  have a := (level_smul (q+1) K (r e)).trans (h.first_le (q+1) he)
  have b := h.second_le q he
  have c := level_mul_le _ _ a a
  have d := level_add q ((r e • K) * (r e • K))
    ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K))
  rw [add_sub_cancel] at d
  rw [sq]
  linarith only [b,c,d]

omit [Extra] in
/-- Two unitary factors which are close to a third one. The product costs one level. -/
theorem swap_ends (q : ℕ) (a b o : Uni N) (M : Matrix N N ℂ) :
    level q ((a : Matrix N N ℂ) * M * (b : Matrix N N ℂ)ᴴ - (o : Matrix N N ℂ) * M * (o : Matrix N N ℂ)ᴴ) ≤
      (level (q+1) ((a : Matrix N N ℂ) - (o : Matrix N N ℂ)) + level (q+1) ((b : Matrix N N ℂ) - (o : Matrix N N ℂ))) *
        level (q+1) M := by
  have e : (a : Matrix N N ℂ) * M * (b : Matrix N N ℂ)ᴴ - (o : Matrix N N ℂ) * M * (o : Matrix N N ℂ)ᴴ =
      ((a : Matrix N N ℂ) - (o : Matrix N N ℂ)) * M * (b : Matrix N N ℂ)ᴴ +
        (o : Matrix N N ℂ) * (M * ((b : Matrix N N ℂ) - (o : Matrix N N ℂ))ᴴ) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [e]
  refine (level_add q _ _).trans ?_
  rw [level_mul_star,level_uni_mul,add_mul]
  refine add_le_add (level_mul q _ _) ((level_mul q _ _).trans_eq ?_)
  rw [level_star,mul_comm]

/-- **A nearly constant change of gauge.** -/
theorem regauge (h : Lump A p u v w K r n ρ s) {k : (Axis → ℤ) → Uni N} {ε : ℕ → ℝ}
    (hk : ∀ q, ∀ b ∈ brick A 3, level q ((k (p + b) : Matrix N N ℂ) - (k p : Matrix N N ℂ)) ≤ ε q) :
    Lump A p (Theory.WilsonVacuum.regauge k u) (Theory.WilsonVacuum.regauge k v) (Theory.WilsonVacuum.regauge k w)
      ((k p : Matrix N N ℂ) * K * (k p : Matrix N N ℂ)ᴴ) r n (fun q => ρ q + 4 * ε (q+1) * n (q+1))
        fun q => s q + 2 * ε (q+1) * n (q+2)^2 := by
  have ε0 (q : ℕ) : 0 ≤ ε q := (level_nonneg q _).trans (hk q 0 zero_brick)
  have near3 (q : ℕ) {e : Cell} (he : e ∈ near A p) :
      level q ((k e.1 : Matrix N N ℂ) - (k p : Matrix N N ℂ)) ≤ ε q ∧
      level q ((k (e.1 + unit e.2) : Matrix N N ℂ) - (k p : Matrix N N ℂ)) ≤ ε q := by
    obtain ⟨a,b⟩ := mem_near.mp he
    rw [mem_brick] at a
    refine ⟨?_,?_⟩
    · have t := hk q (e.1 - p) (mem_brick.mpr fun c => by
        have := a c
        split_ifs at this ⊢ with hc
        · push_cast at this ⊢
          omega
        · exact this)
      rwa [add_sub_cancel] at t
    · have t := hk q (e.1 + unit e.2 - p) (mem_brick.mpr fun c => by
        have t := a c
        have z : (e.1 + unit e.2 - p) c = (e.1 - p) c + (unit e.2 : Axis → ℤ) c := by
          simp only [Pi.sub_apply,Pi.add_apply]
          ring
        rw [z]
        by_cases j : c = e.2
        · subst j
          rw [ite_eq_left b] at t ⊢
          simp only [unit,Pi.single_eq_same]
          push_cast at t ⊢
          omega
        · have y : (unit e.2 : Axis → ℤ) c = 0 := by simp [unit,j]
          rw [y,add_zero]
          split_ifs at t ⊢ with hc
          · push_cast at t ⊢
            omega
          · exact t)
      rwa [add_sub_cancel] at t
  let o : Matrix N N ℂ := k p
  let σ (e : Cell) (M : Matrix N N ℂ) : Matrix N N ℂ :=
    (k e.1 : Matrix N N ℂ) * M * (k (e.1 + unit e.2) : Matrix N N ℂ)ᴴ
  have val (y : Cell → Uni N) (e : Cell) :
      ((WilsonVacuum.regauge k y e : Uni N) : Matrix N N ℂ) = σ e (y e) := rfl
  have nσ (q : ℕ) (e : Cell) (M : Matrix N N ℂ) : level q (σ e M) = level q M := by
    simp only [σ]
    rw [level_mul_star,level_uni_mul]
  have dσ (q : ℕ) {e : Cell} (he : e ∈ near A p) (M : Matrix N N ℂ) :
      level q (σ e M - o * M * oᴴ) ≤ 2 * ε (q+1) * level (q+1) M := by
    refine (swap_ends q _ _ (k p) M).trans ?_
    have a := (near3 (q+1) he).1
    have b := (near3 (q+1) he).2
    exact mul_le_mul_of_nonneg_right (by linarith only [a,b]) (level_nonneg _ _)
  have sσ (e : Cell) (M M' : Matrix N N ℂ) : σ e (M - M') = σ e M - σ e M' := by
    simp only [σ,Matrix.mul_sub,Matrix.sub_mul]
  have aσ (e : Cell) (M M' : Matrix N N ℂ) : σ e (M + M') = σ e M + σ e M' := by
    simp only [σ,Matrix.mul_add,Matrix.add_mul]
  have mσ (e : Cell) (c : ℝ) (M : Matrix N N ℂ) : σ e (c • M) = c • σ e M := by
    simp only [σ,Matrix.mul_smul,Matrix.smul_mul]
  have co (c : ℝ) : c • (o * K * oᴴ) = o * (c • K) * oᴴ := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  have pr (M M' : Matrix N N ℂ) : (o * M * oᴴ) * (o * M' * oᴴ) = o * (M * M') * oᴴ := by
    have q : oᴴ * o = 1 := star_mul_coe (k p)
    calc _ = o * M * (oᴴ * o) * M' * oᴴ := by noncomm_ring
      _ = _ := by rw [q]; noncomm_ring
  refine ⟨?_,fun e he hn => ?_,fun q => ?_,fun q => ?_,fun q => ?_⟩
  · change (o * K * oᴴ)ᴴ = -(o * K * oᴴ)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h.skew]
    noncomm_ring
  · obtain ⟨a,b,c⟩ := h.out e he hn
    refine ⟨?_,?_,c⟩ <;> rw [regauge_apply,regauge_apply]
    · rw [a]
    · rw [b]
  · refine (sum_congr rfl fun e _ => ?_).trans_le (h.first q)
    rw [level_mul_star,level_uni_mul]
  · have t : ∀ e ∈ near A p, level q (((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) -
        ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) - r e • (o * K * oᴴ)) +
        level q (((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
        ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) + r e • (o * K * oᴴ)) ≤
        (level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) +
          level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K)) +
          4 * ε (q+1) * (|r e| * level (q+1) K) := fun e he => by
      have t := (dσ q he (r e • K)).trans
        (mul_le_mul_of_nonneg_left (level_smul (q+1) K (r e)) (mul_nonneg zero_le_two (ε0 _)))
      have e1 : ((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) -
          ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) - r e • (o * K * oᴴ) =
          σ e ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) + (σ e (r e • K) - o * (r e • K) * oᴴ) := by
        rw [val,val,sσ,sσ,co]
        abel
      have e2 : ((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
          ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) + r e • (o * K * oᴴ) =
          σ e ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K) - (σ e (r e • K) - o * (r e • K) * oᴴ) := by
        rw [val,val,aσ,sσ,co]
        abel
      have a1 := level_add q (σ e ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K))
        (σ e (r e • K) - o * (r e • K) * oᴴ)
      have a2 := level_sub q (σ e ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K))
        (σ e (r e • K) - o * (r e • K) * oᴴ)
      rw [nσ] at a1 a2
      rw [e1,e2]
      linarith only [a1,a2,t]
    refine (sum_le_sum t).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add (h.rest q) (mul_le_mul_of_nonneg_left (h.first (q+1)) (mul_nonneg (by norm_num) (ε0 _)))
  · have t : ∀ e ∈ near A p, level q (((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) +
        ((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
        (2:ℝ) • ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) -
        (r e • (o * K * oᴴ)) * (r e • (o * K * oᴴ))) ≤
        level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)) +
          2 * ε (q+1) * n (q+2) * (|r e| * level (q+2) K) := fun e he => by
      have t := dσ q he ((r e • K) * (r e • K))
      have a := level_smul (q+2) K (r e)
      have t2 := level_mul_le (n := q+1) _ _ (a.trans (h.first_le (q+2) (mem_near.mp he).2)) a
      have e1 : ((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) +
          ((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
          (2:ℝ) • ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) -
          (r e • (o * K * oᴴ)) * (r e • (o * K * oᴴ)) =
          σ e ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)) +
            (σ e ((r e • K) * (r e • K)) - o * ((r e • K) * (r e • K)) * oᴴ) := by
        rw [val,val,val,sσ,sσ,aσ,mσ,co,pr]
        abel
      have a1 := level_add q (σ e ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) -
        (r e • K) * (r e • K))) (σ e ((r e • K) * (r e • K)) - o * ((r e • K) * (r e • K)) * oᴴ)
      rw [nσ] at a1
      rw [e1]
      have t3 := mul_le_mul_of_nonneg_left t2 (mul_nonneg zero_le_two (ε0 (q+1)))
      linarith only [a1,t,t3]
    refine (sum_le_sum t).trans ?_
    rw [sum_add_distrib,← mul_sum]
    have z := mul_le_mul_of_nonneg_left (h.first (q+2)) (mul_nonneg (mul_nonneg zero_le_two (ε0 (q+1))) (h.n0 (q+2)))
    exact add_le_add (h.second q) (z.trans_eq (by ring))

omit [Fintype N] [DecidableEq N] [Nonempty N] in
theorem sum_near {E : Type*} [AddCommMonoid E] (f : Cell → E) (p Z : Axis → ℤ) :
    ∑ e ∈ near A (p - Z), f (e.1 + Z,e.2) = ∑ e ∈ near A p, f e := WilsonBump.sum_near f p Z

omit [Nonempty N] in
theorem shift (h : Lump A p u v w K r n ρ s) (Z : Axis → ℤ) :
    Lump A (p - Z) (Theory.WilsonInfinite.shift Z u) (Theory.WilsonInfinite.shift Z v) (Theory.WilsonInfinite.shift Z w) K
      (fun e => r (e.1 + Z,e.2)) n ρ s where
  skew := h.skew
  out := fun e he hn => h.out (e.1 + Z,e.2) he fun k => hn (by
    rw [mem_near] at k ⊢
    exact ⟨by rw [sub_sub_eq_add_sub]; exact k.1,k.2⟩)
  first := fun q => (sum_near (fun e => |r e| * level q K) p Z).trans_le (h.first q)
  rest := fun q => (sum_near (fun e => level q ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K) +
    level q ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K)) p Z).trans_le (h.rest q)
  second := fun q => (sum_near (fun e => level q ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) -
    (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K))) p Z).trans_le (h.second q)

end Lump

end
end Theory.WilsonLump
