import math.WilsonLevelMid
import math.WilsonTwistF
/-!
# Terms of the first and of the second order in the normalised norms

Let u be a unitary matrix close to 1. `Germ q n l δ u L` says that the distance of u from 1 is at most n δ in the norm
of level q+1, and that u - 1 is L up to l δ² in the norm of level q. A product of two small matrices costs one level,
so these statements are closed under products and inverses (`Germ.mul`, `Germ.inv`), where the terms L add up. The
average of matrices u_i with the bounds δ_i has the mean of the L_i as its term of the first order, and the errors are
bounded by the mean of the squares δ_i² (`Germ.mid`). Paths of links which are close to 1 are treated in `leg_germ`
and `way_level`. The constants do not depend on the size of the matrices.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistOrder
open Finset Matrix Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonTwist
open Theory.WilsonBend Theory.WilsonTwistStep Theory.TraceMatrix Theory.WilsonLevel
open scoped BigOperators
noncomputable section

section
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

theorem level_off_one (q : ℕ) : level q (off (1 : Uni N)) = 0 := by rw [off_one,level_zero]

theorem level_off_mul (q : ℕ) (u v : Uni N) : level q (off (u * v)) ≤ level q (off u) + level q (off v) :=
  level_mul_sub_one q u v

theorem level_off_inv (q : ℕ) (u : Uni N) : level q (off u⁻¹) = level q (off u) := level_inv_sub_one q u

theorem level_off_conj (q : ℕ) (u v : Uni N) : level q (off (v * u * v⁻¹)) = level q (off u) :=
  level_conj_sub_one q u v

/-- The inverse of 1 + A is 1 - A up to the second order. -/
theorem level_inv_near (q : ℕ) (u : Uni N) : level q (off u⁻¹ + off u) ≤ level (q+1) (off u)^2 := by
  rw [off_inv,level_neg,pow_two]
  exact level_mul_le _ _ (level_star _ _).le le_rfl

/-- The conjugation by a matrix close to 1 changes a matrix close to 1 only to the second order. -/
theorem level_conj_near (q : ℕ) (u w : Uni N) :
    level q (off (w⁻¹ * u * w) - off u) ≤ 2 * level (q+1) (off w) * level (q+1) (off u) := by
  have k := star_mul_coe w
  have e : off (w⁻¹ * u * w) - off u = (w : Matrix N N ℂ)ᴴ * (off u * off w - off w * off u) := by
    have r : off u * off w - off w * off u = (u : Matrix N N ℂ) * w - (w : Matrix N N ℂ) * u := by
      rw [off,off]
      noncomm_ring
    rw [r,off_sub,Submonoid.coe_mul,Submonoid.coe_mul,WilsonCayley.coe_inv,Matrix.mul_sub,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.one_mul]
  rw [e,level_star_mul]
  have a := level_mul q (off u) (off w)
  have b := level_mul q (off w) (off u)
  have c := level_sub q (off u * off w) (off w * off u)
  linarith only [a,b,c]

/-- A matrix between two unitary matrices close to 1. -/
theorem level_between (q : ℕ) (g g' : Uni N) (D : Matrix N N ℂ) :
    level q ((g : Matrix N N ℂ) * D * (g' : Matrix N N ℂ)ᴴ - D) ≤
      (level (q+1) (off g) + level (q+1) (off g')) * level (q+1) D := by
  have e : (g : Matrix N N ℂ) * D * (g' : Matrix N N ℂ)ᴴ - D =
      off g * D * (g' : Matrix N N ℂ)ᴴ + D * (off g')ᴴ := by
    rw [off,off,conjTranspose_sub,conjTranspose_one]
    noncomm_ring
  have a := level_mul q (off g) D
  have b := level_mul q D (off g')ᴴ
  rw [level_star] at b
  rw [e]
  refine (level_add _ _ _).trans ?_
  rw [level_mul_star]
  linarith only [a,b]

/-- The mean of conjugated matrices u_i⁻¹ is minus the mean of the u_i up to the second order. -/
theorem level_conj_mean {ι : Type*} {s : Finset ι} (q : ℕ) (hs : s.Nonempty) {W u : ι → Uni N} (g : Uni N)
    {κ δ : ℝ} (hW : ∀ i ∈ s, level (q+1) (off (W i)) ≤ κ * δ) (hu : ∀ i ∈ s, level (q+1) (off (u i)) ≤ δ) :
    level q (𝔼 i ∈ s, off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i)) ≤
      level q (𝔼 i ∈ s, off (u i)) + (2*κ+1) * δ^2 := by
  have one : ∀ i ∈ s, level q (off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) +
      (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ) ≤ (2*κ+1) * δ^2 := fun i hi => by
    have e : off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) + (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ =
        (off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) - off (g * (u i)⁻¹ * g⁻¹)) +
          (g : Matrix N N ℂ) * (off (u i)⁻¹ + off (u i)) * (g : Matrix N N ℂ)ᴴ := by
      rw [off_conj (u i)⁻¹ g,Matrix.mul_add,Matrix.add_mul]
      abel
    have a := level_conj_near q (g * (u i)⁻¹ * g⁻¹) (W i)
    rw [level_off_conj,level_off_inv] at a
    have b := (level_inv_near q (u i)).trans (pow_le_pow_left₀ (level_nonneg _ _) (hu i hi) 2)
    have c : level q ((g : Matrix N N ℂ) * (off (u i)⁻¹ + off (u i)) * (g : Matrix N N ℂ)ᴴ) ≤ δ^2 := by
      rw [level_mul_star,level_uni_mul]
      exact b
    have d := mul_le_mul (hW i hi) (hu i hi) (level_nonneg _ _) ((level_nonneg _ _).trans (hW i hi))
    rw [e]
    refine (level_add _ _ _).trans ?_
    calc _ ≤ 2 * (κ * δ * δ) + δ^2 := by linarith only [a,c,d]
      _ = _ := by ring
  have e : 𝔼 i ∈ s, off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) =
      𝔼 i ∈ s, (off ((W i)⁻¹ * (g * (u i)⁻¹ * g⁻¹) * W i) +
        (g : Matrix N N ℂ) * off (u i) * (g : Matrix N N ℂ)ᴴ) -
      (g : Matrix N N ℂ) * (𝔼 i ∈ s, off (u i)) * (g : Matrix N N ℂ)ᴴ := by
    rw [expect_add_distrib,mul_expect,expect_mul,add_sub_cancel_right]
  rw [e,add_comm]
  refine (level_sub _ _ _).trans (add_le_add ?_ ?_)
  · exact (level_mean _ _ _).trans (Finset.expect_le hs one)
  · rw [level_mul_star,level_uni_mul]

/-! ## The first order -/

/-- The distance of u from 1 is at most n δ at the level q+1, and u - 1 is L up to l δ² at the level q. -/
structure Germ (q : ℕ) (n l δ : ℝ) (u : Uni N) (L : Matrix N N ℂ) : Prop where
  size : level (q+1) (off u) ≤ n * δ
  line : level q (off u - L) ≤ l * δ^2

namespace Germ
variable {q : ℕ} {n l n' l' δ : ℝ} {u v : Uni N} {L L' : Matrix N N ℂ}

theorem self (h : level (q+1) (off u) ≤ n * δ) : Germ q n 0 δ u (off u) :=
  ⟨h,by rw [sub_self,level_zero,zero_mul]⟩

omit [Nonempty N] in
theorem congr (h : Germ q n l δ u L) (e : L = L') : Germ q n l δ u L' := e ▸ h

omit [Nonempty N] in
theorem mono (h : Germ q n l δ u L) (δ0 : 0 ≤ δ) (hn : n ≤ n') (hl : l ≤ l') : Germ q n' l' δ u L :=
  ⟨h.size.trans (mul_le_mul_of_nonneg_right hn δ0),h.line.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg δ))⟩

theorem mul (h : Germ q n l δ u L) (k : Germ q n' l' δ v L') :
    Germ q (n+n') (l+l'+n*n') δ (u * v) (L + L') := by
  refine ⟨(level_off_mul _ u v).trans ((add_le_add h.size k.size).trans_eq (by ring)),?_⟩
  have e : off (u * v) - (L + L') = (off u - L) + (off v - L') + off u * off v := by
    rw [off_mul]
    abel
  have a := (level_mul q (off u) (off v)).trans
    (mul_le_mul h.size k.size (level_nonneg _ _) ((level_nonneg _ _).trans h.size))
  rw [e]
  have b := level_add q (off u - L + (off v - L')) (off u * off v)
  have c := level_add q (off u - L) (off v - L')
  have p := h.line
  have r := k.line
  calc _ ≤ l * δ^2 + l' * δ^2 + n * δ * (n' * δ) := by linarith only [a,b,c,p,r]
    _ = _ := by ring

theorem inv (h : Germ q n l δ u L) : Germ q n (l+n^2) δ u⁻¹ (-L) := by
  refine ⟨(level_off_inv _ u).trans_le h.size,?_⟩
  have e : off u⁻¹ - -L = (off u⁻¹ + off u) - (off u - L) := by abel
  have a := (level_inv_near q u).trans (pow_le_pow_left₀ (level_nonneg _ _) h.size 2)
  have b := level_sub q (off u⁻¹ + off u) (off u - L)
  have p := h.line
  rw [e]
  calc _ ≤ (n * δ)^2 + l * δ^2 := by linarith only [a,b,p]
    _ = _ := by ring

/-- **The first order of an average is the mean value.** -/
theorem mid {ι : Type*} {s : Finset ι} {o : ι} (ho : o ∈ s) {δ : ι → ℝ} {ρ : ℝ} (δ0 : ∀ i ∈ s, 0 ≤ δ i)
    (hρ : δ o ≤ ρ) (h2 : 𝔼 i ∈ s, δ i^2 ≤ ρ^2) {n l : ℝ} (n0 : 0 ≤ n) (l0 : 0 ≤ l) {u : ι → Uni N}
    {L : ι → Matrix N N ℂ} (h : ∀ i ∈ s, Germ q n l (δ i) (u i) (L i)) :
    Germ q (3*n) (8*n^2+l) ρ (WilsonCayley.mid s o u) (𝔼 i ∈ s, L i) := by
  have hs : s.Nonempty := ⟨o,ho⟩
  have ρ0 : 0 ≤ ρ := (δ0 o ho).trans hρ
  have m1 : 𝔼 i ∈ s, δ i ≤ ρ := le_of_sq_le_sq ((sq_expect_le s δ).trans h2) ρ0
  have so := (h o ho).size
  constructor
  · have a := level_mid_sub (s := s) (o := o) (u := u) (q+1)
    have b : 𝔼 i ∈ s, level (q+1) ((u i : Matrix N N ℂ) - (u o : Matrix N N ℂ)) ≤ 𝔼 i ∈ s, (n * δ i + n * δ o) := by
      refine expect_le_expect fun i hi => ?_
      rw [← off_sub]
      exact (level_sub _ _ _).trans (add_le_add (h i hi).size so)
    rw [expect_add_distrib,expect_const hs,← mul_expect] at b
    have c : off (WilsonCayley.mid s o u) =
        ((WilsonCayley.mid s o u : Matrix N N ℂ) - (u o : Matrix N N ℂ)) + off (u o) := (sub_add_sub_cancel _ _ _).symm
    have d := level_add (q+1) ((WilsonCayley.mid s o u : Matrix N N ℂ) - (u o : Matrix N N ℂ)) (off (u o))
    rw [c]
    have e1 := mul_le_mul_of_nonneg_left m1 n0
    have e2 := mul_le_mul_of_nonneg_left hρ n0
    linarith only [a,b,d,so,e1,e2]
  · have a := level_mid_linear (o := o) (u := u) q hs
    have b : level q (𝔼 i ∈ s, off (u i) - 𝔼 i ∈ s, L i) ≤ l * 𝔼 i ∈ s, δ i^2 := by
      rw [← expect_sub_distrib,mul_expect]
      exact (level_mean _ _ _).trans (expect_le_expect fun i hi => (h i hi).line)
    have c : 𝔼 i ∈ s, level (q+1) ((u i : Matrix N N ℂ) - 1)^2 ≤ n^2 * 𝔼 i ∈ s, δ i^2 := by
      rw [mul_expect]
      refine expect_le_expect fun i hi => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (level_nonneg _ _) (h i hi).size 2
    have d : level (q+1) ((u o : Matrix N N ℂ) - 1)^2 ≤ n^2 * ρ^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (level_nonneg _ _) (so.trans (mul_le_mul_of_nonneg_left hρ n0)) 2
    have e : off (WilsonCayley.mid s o u) - 𝔼 i ∈ s, L i =
        ((WilsonCayley.mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, ((u i : Matrix N N ℂ) - 1)) +
          (𝔼 i ∈ s, off (u i) - 𝔼 i ∈ s, L i) := (sub_add_sub_cancel _ _ _).symm
    rw [e]
    refine (level_add _ _ _).trans ?_
    have c' := c.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg n))
    have b' := b.trans (mul_le_mul_of_nonneg_left h2 l0)
    linarith only [a,b',c',d]

end Germ

end

/-! ## Paths -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {z : Cell → Uni N} {v b : Axis → ℤ}
  {c : Axis} {ε : ℝ} (q : ℕ)

/-- The first order of a straight line. -/
theorem leg_germ (ε0 : 0 ≤ ε) (n : ℕ)
    (h : ∀ k : ℕ, k < n → level (q+1) (off (z (v + (k:ℤ) • unit c,c))) ≤ ε) :
    Germ q n (n^2) ε (leg z v c n) (∑ k ∈ range n, off (z (v + (k:ℤ) • unit c,c))) := by
  induction n with
  | zero =>
    have e : leg z v c ((0:ℕ):ℤ) = 1 := rfl
    rw [e,Finset.sum_range_zero]
    exact ⟨by simp [level_off_one],by simp [off_one,level_zero]⟩
  | succ n ih =>
    have a := ih fun k hk => h k (by omega)
    have b := Germ.self (n := 1) (δ := ε) (by rw [one_mul]; exact h n (by omega))
    have e : ((n+1 : ℕ) : ℤ) = (n:ℤ) + 1 := Nat.cast_succ n
    rw [e,leg_succ,Finset.sum_range_succ]
    refine (a.mul b).mono ε0 (by push_cast; exact le_rfl) ?_
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]

theorem leg_level_nat (n : ℕ) (h : ∀ k : ℕ, k < n → level q (off (z (v + (k:ℤ) • unit c,c))) ≤ ε) :
    level q (off (leg z v c n)) ≤ n * ε := by
  induction n with
  | zero =>
    have e : leg z v c ((0:ℕ):ℤ) = 1 := rfl
    rw [e,level_off_one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have a := ih fun k hk => h k (by omega)
    have b := h n (by omega)
    have e : ((n+1 : ℕ) : ℤ) = (n:ℤ) + 1 := Nat.cast_succ n
    have k := level_off_mul q (leg z v c n) (z (v + (n:ℤ) • unit c,c))
    rw [e,leg_succ]
    push_cast
    linarith only [a,b,k]

theorem leg_level (n : ℤ)
    (h : ∀ t : ℤ, min 0 n ≤ t → t < max 0 n → level q (off (z (v + t • unit c,c))) ≤ ε) :
    level q (off (leg z v c n)) ≤ |(n:ℝ)| * ε := by
  rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · have a := leg_level_nat q (z := z) (v := v) (c := c) k fun t ht => h t (by omega) (by omega)
    simpa using a
  · have a := leg_level_nat q (z := z) (v := v - (k:ℤ) • unit c) (c := c) k fun t ht => by
      have b := h (t-k) (by omega) (by omega)
      rwa [show v + ((t:ℤ)-k) • unit c = v - (k:ℤ) • unit c + (t:ℤ) • unit c by module] at b
    rw [leg_neg,level_off_inv]
    simpa using a

theorem trek_level {r m : ℕ} (ε0 : 0 ≤ ε) (hb : ∀ i, |b i| ≤ m)
    (h : ∀ v ∈ brick univ r, ∀ c, b c ≠ 0 → level q (off (z (v,c))) ≤ ε) (l : List Axis) (nd : l.Nodup)
    {v : Axis → ℤ} (st : Stays univ r v b l) (hv : v ∈ brick univ r) :
    level q (off (trek z b l v)) ≤ l.length * (m * ε) := by
  induction l generalizing v with
  | nil => simp [trek,level_off_one]
  | cons c l ih =>
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
    have i := ih n2 (st.move n1) (st.mem hv)
    have a := leg_level q (z := z) (v := v) (c := c) (ε := ε) (b c) fun t t0 t1 =>
      h _ (brick_mid hv (mem_univ c) (st c (by simp)).1 t0 t1.le) c fun k => by
        rw [k] at t0 t1
        simp at t0 t1
        omega
    have p : |((b c : ℤ) : ℝ)| * ε ≤ m * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hb c) ε0
    rw [trek,List.length_cons]
    push_cast
    have w := level_off_mul q (leg z v c (b c)) (trek z b l (v + b c • unit c))
    linarith only [w,i,a,p]

/-- A path in a region where all links are close to 1. -/
theorem way_level {r m : ℕ} (ε0 : 0 ≤ ε) (hb : ∀ i, |b i| ≤ m)
    (h : ∀ v ∈ brick univ r, ∀ c, b c ≠ 0 → level q (off (z (v,c))) ≤ ε) (hv : v ∈ brick univ r)
    (hv' : v + b ∈ brick univ r) : level q (off (way z v b)) ≤ Fintype.card Axis * (m * ε) := by
  have a := trek_level q ε0 hb h (List.finRange _) (List.nodup_finRange _) (v := v)
    (fun i _ => ⟨brick_abs hv' i,fun k => absurd (mem_univ i) k⟩) hv
  rw [List.length_finRange] at a
  rw [Fintype.card_fin]
  exact a

/-- A straight line of lines close to 1. -/
theorem row_germ {m : ℕ} {δ : ℝ} (δ0 : 0 ≤ δ) (hb : b ∈ brick univ m)
    (h : ∀ v ∈ brick univ (3*m+1), level (q+1) (off (z (v,c))) ≤ δ) :
    Germ q (bulk m) (bulk m^2) δ (leg z b c (wide m)) (∑ k ∈ range (2*m+1), off (z (b + (k:ℤ) • unit c,c))) := by
  have a := leg_germ q (z := z) (v := b) (c := c) δ0 (2*m+1) fun k hk => h _ (row_near hb c hk)
  rw [wide_cast] at a
  exact a.mono δ0 (bulk_wide m) (pow_le_pow_left₀ (Nat.cast_nonneg _) (bulk_wide m) 2)

end

end
end Theory.WilsonTwistOrder
