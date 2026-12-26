import math.WilsonBumpLevel

/-!
# The recursion at an arbitrary site

`level` is the step from one level to the next for a change near any site p; the corresponding site
p' of the coarse lattice satisfies |p - B p'| ≤ m. If all links in a region are close to 1, then so are
the transports (`way_small`) and the block averages (`knit_small`).
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonTriple
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}
  {p : Axis → ℤ} {u v w : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ} {n ρ s : ℝ}

theorem sum_near {E : Type*} [AddCommMonoid E] (f : Cell → E) (p Z : Axis → ℤ) :
    ∑ e ∈ near A (p - Z), f (e.1 + Z,e.2) = ∑ e ∈ near A p, f e := by
  refine Finset.sum_nbij' (fun e => (e.1 + Z,e.2)) (fun e => (e.1 - Z,e.2)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_near] at he ⊢
    exact ⟨by rw [← sub_sub_eq_add_sub]; exact he.1,he.2⟩
  · intro e he
    rw [mem_near] at he ⊢
    exact ⟨by rw [sub_sub_sub_cancel_right]; exact he.1,he.2⟩
  · intro e _
    simp
  · intro e _
    simp
  · intro e _
    rfl

theorem Bump.shift (h : Bump A p u v w K r n ρ s) (Z : Axis → ℤ) :
    Bump A (p - Z) (shift Z u) (shift Z v) (shift Z w) K (fun e => r (e.1 + Z,e.2)) n ρ s where
  skew := h.skew
  out := fun e he hn => h.out (e.1 + Z,e.2) he fun k => hn (by
    rw [mem_near] at k ⊢
    exact ⟨by rw [sub_sub_eq_add_sub]; exact k.1,k.2⟩)
  first := (sum_near (fun e => ‖r e • K‖) p Z).trans_le h.first
  rest := (sum_near (fun e => ‖(v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K‖ +
    ‖(w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K‖) p Z).trans_le h.rest
  second := (sum_near (fun e => ‖(v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) -
    (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)‖) p Z).trans_le h.second

/-- **From one level to the next.** The constant depends only on m, on the dimension, on the size of the
matrices and on the bound B for all sizes. -/
theorem level (A : Finset Axis) (N : Type) [Fintype N] [DecidableEq N] (hm : 1 ≤ m) {B : ℝ}
    (B0 : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v w τ : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ}
      {p p' : Axis → ℤ} {ε n ρ s : ℝ}, p - wide m • p' ∈ brick A m → Bump A p u v w K r n ρ s →
      0 ≤ ε → ε ≤ B → n ≤ B → ρ ≤ B →
      (∀ e : Cell, e.2 ∈ A → e.1 - wide m • p' ∈ brick A (8*m+4) →
        ‖(u e : Matrix N N ℂ) - 1‖ ≤ ε ∧ ‖(v e : Matrix N N ℂ) - 1‖ ≤ ε ∧
          ‖(w e : Matrix N N ℂ) - 1‖ ≤ ε ∧ ‖(τ e : Matrix N N ℂ) - 1‖ ≤ ε) →
      ∃ r', Bump A p' (step A m u τ) (step A m v τ) (step A m w τ) K r' (ratio A m * n)
        (ratio A m * ρ + C * (ε * (n + ρ)))
        (ratio A m * s + C * (ε * s + ε * (n + ρ)^2 + (n + ρ) * ρ + (n + ρ)^3)) := by
  obtain ⟨C,C0,h⟩ := level_zero (m := m) A N hm B0
  refine ⟨C,C0,fun {u v w τ K r p p' ε n ρ s} hp b ε0 ε1 n1 ρ1 near => ?_⟩
  let Z := wide m • p'
  have hz (e : Cell) (h2 : e.1 ∈ brick A (8*m+4)) : e.1 + Z - wide m • p' ∈ brick A (8*m+4) := by
    rwa [add_sub_cancel_right]
  let d : Local A m N B :=
    { u := shift Z u, v := shift Z v, w := shift Z w, τ := shift Z τ, K := K
      r := fun e => r (e.1 + Z,e.2), p := p - Z, ε := ε, n := n, ρ := ρ, s := s
      block := hp, bump := b.shift Z
      hu := fun e h1 h2 => (near (e.1 + Z,e.2) h1 (hz e h2)).1
      hv := fun e h1 h2 => (near (e.1 + Z,e.2) h1 (hz e h2)).2.1
      hw := fun e h1 h2 => (near (e.1 + Z,e.2) h1 (hz e h2)).2.2.1
      hτ := fun e h1 h2 => (near (e.1 + Z,e.2) h1 (hz e h2)).2.2.2
      ε0 := ε0, ε1 := ε1, n1 := n1, ρ1 := ρ1 }
  have k := (h d).shift (-p')
  have back (x : Cell → Uni N) : WilsonInfinite.shift (-p') (step A m (WilsonInfinite.shift Z x)
      (WilsonInfinite.shift Z τ)) = step A m x τ := by
    rw [step_shift]
    funext e
    simp only [WilsonInfinite.shift,neg_add_cancel_right]
  simp only [d,back,zero_sub,neg_neg] at k
  exact ⟨_,k⟩

/-! ## Fields which are close to 1 -/

section
variable {x : Cell → Uni N} {lo hi : Axis → ℤ} {ε : ℝ}

theorem leg_small {v : Axis → ℤ} {c : Axis} (n : ℕ)
    (h : ∀ k < n, ‖(x (v + (k:ℤ) • unit c,c) : Matrix N N ℂ) - 1‖ ≤ ε) :
    ‖((leg x v c n : Uni N) : Matrix N N ℂ) - 1‖ ≤ n * ε := by
  induction n with
  | zero => rw [Nat.cast_zero,leg_zero]; simp
  | succ n ih =>
    rw [Nat.cast_succ,leg_succ]
    push_cast
    rw [add_mul,one_mul]
    exact (norm_mul_sub_one _ _).trans (add_le_add (ih fun k hk => h k (by omega)) (h n (by omega)))

theorem leg_small_int {v : Axis → ℤ} {c : Axis} {n : ℤ} {M : ℕ} (hn : |n| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → ‖(x e : Matrix N N ℂ) - 1‖ ≤ ε) (a : lo ≤ v) (a' : v ≤ hi)
    (k : lo ≤ v + n • unit c) (k' : v + n • unit c ≤ hi) :
    ‖((leg x v c n : Uni N) : Matrix N N ℂ) - 1‖ ≤ M * ε := by
  have ahead (v : Axis → ℤ) (n : ℕ) (a : lo ≤ v) (k' : v + (n:ℤ) • unit c ≤ hi) (q : n ≤ M) :
      ‖((leg x v c n : Uni N) : Matrix N N ℂ) - 1‖ ≤ M * ε := by
    refine (leg_small n fun k hk => h _ ⟨?_,?_⟩).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast q) ε0)
    · exact a.trans (le_add_of_nonneg_right (zsmul_nonneg (unit_nonneg c) (Nat.cast_nonneg k)))
    · change v + (k:ℤ) • unit c + unit c ≤ hi
      rw [add_assoc,← add_one_zsmul]
      exact step_le (by omega) k'
  rcases Int.eq_nat_or_neg n with ⟨q,rfl | rfl⟩
  · exact ahead v q a k' (by rw [Nat.abs_cast] at hn; exact_mod_cast hn)
  · rw [neg_smul,← sub_eq_add_neg] at k
    rw [leg_neg,norm_inv_sub_one]
    refine ahead _ q k (by rwa [sub_add_cancel]) ?_
    rw [abs_neg,Nat.abs_cast] at hn
    exact_mod_cast hn

theorem trek_small {b : Axis → ℤ} {M : ℕ} (hb : ∀ i, |b i| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → ‖(x e : Matrix N N ℂ) - 1‖ ≤ ε) (l : List Axis) (nd : l.Nodup)
    {v : Axis → ℤ} (a : lo ≤ v) (a' : v ≤ hi) (k : ∀ i ∈ l, lo i ≤ v i + b i ∧ v i + b i ≤ hi i) :
    ‖((trek x b l v : Uni N) : Matrix N N ℂ) - 1‖ ≤ l.length * (M * ε) := by
  induction l generalizing v with
  | nil => simp [trek]
  | cons c l ih =>
    obtain ⟨hc,nd⟩ := List.nodup_cons.mp nd
    have e (i : Axis) : (v + b c • unit c) i = if i = c then v i + b i else v i := by
      by_cases j : i = c
      · subst j; simp [unit]
      · simp [unit,j]
    have t : lo ≤ v + b c • unit c := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).1
      · exact a i
    have t' : v + b c • unit c ≤ hi := fun i => by
      rw [e]
      split_ifs with j
      · exact (k i (by simp [j])).2
      · exact a' i
    have one := leg_small_int (hb c) ε0 h a a' t t'
    have two := ih nd t t' fun i hi => by
      rw [e,ite_eq_right (show ¬i = c from fun j => hc (j ▸ hi))]
      exact k i (List.mem_cons_of_mem c hi)
    rw [trek,List.length_cons]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have q := norm_mul_sub_one (leg x v c (b c)) (trek x b l (v + b c • unit c))
    linarith only [q,one,two]

/-- A transport in a region where all links are close to 1. -/
theorem way_small {v b : Axis → ℤ} {M : ℕ} (hb : ∀ i, |b i| ≤ M) (ε0 : 0 ≤ ε)
    (h : ∀ e, Within lo hi e → ‖(x e : Matrix N N ℂ) - 1‖ ≤ ε) (a : lo ≤ v) (a' : v ≤ hi)
    (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    ‖((way x v b : Uni N) : Matrix N N ℂ) - 1‖ ≤ Fintype.card Axis * (M * ε) := by
  have t := trek_small hb ε0 h (List.finRange _) (List.nodup_finRange _) a a' fun i _ => ⟨k i,k' i⟩
  rw [List.length_finRange] at t
  have e : (Fintype.card Axis : ℝ) = ((Extra.D + 3 : ℕ) : ℝ) :=
    congrArg Nat.cast (Fintype.card_fin (Extra.D + 3))
  rw [e]
  exact t

/-- A block average in a region where all links are close to 1. -/
theorem knit_small (ε0 : 0 ≤ ε) {e : Cell} (h : ∀ f, Within (wide m • e.1 - rad A m)
      (wide m • (e.1 + unit e.2) + rad A m) f → ‖(x f : Matrix N N ℂ) - 1‖ ≤ ε) :
    ‖((knit A m x e : Uni N) : Matrix N N ℂ) - 1‖ ≤
      3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) := by
  have one (b : Axis → ℤ) (hb : b ∈ brick A m) : ‖((strand m x e b : Uni N) : Matrix N N ℂ) - 1‖ ≤
      (2 * (Fintype.card Axis * m) + (2*m+1)) * ε := by
    obtain ⟨⟨⟨a,a'⟩,k,k'⟩,⟨c,c'⟩,l,l'⟩ := strand_box (y := e.1) hb e.2
    have B := WilsonBend.brick_abs hb
    have s1 := way_small B ε0 h a a' k k'
    have s2 := way_small B ε0 h c c' l l'
    have t : wide m • e.1 + b + wide m • unit e.2 = wide m • (e.1 + unit e.2) + b := by
      rw [smul_add,add_right_comm]
    have s3 := leg_small_int (M := 2*m+1) (n := wide m) (c := e.2) (by
      rw [abs_of_pos (wide_pos m)]; simp [wide]) ε0 h k k' (by rwa [t]) (by rwa [t])
    have q := (norm_mul_sub_one (way x (wide m • e.1) b * leg x (wide m • e.1 + b) e.2 (wide m))
      (way x (wide m • (e.1 + unit e.2)) b)⁻¹).trans
        (add_le_add_left (norm_mul_sub_one _ _) _)
    rw [norm_inv_sub_one] at q
    refine q.trans ?_
    push_cast at s3
    nlinarith only [s1,s2,s3]
  have o := one 0 zero_brick
  have k := norm_mid_sub (s := brick A m) (o := 0) (u := strand m x e)
  have k' : 𝔼 b ∈ brick A m, ‖((strand m x e b : Uni N) : Matrix N N ℂ) - ((strand m x e 0 : Uni N) : Matrix N N ℂ)‖ ≤
      2 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) :=
    expect_le ⟨0,zero_brick⟩ fun b hb => by
      have := norm_sub_le (((strand m x e b : Uni N) : Matrix N N ℂ) - 1) (((strand m x e 0 : Uni N) : Matrix N N ℂ) - 1)
      rw [sub_sub_sub_cancel_right] at this
      linarith only [this,one b hb,o]
  have := norm_add_le (((mid (brick A m) 0 (strand m x e) : Uni N) : Matrix N N ℂ) -
    ((strand m x e 0 : Uni N) : Matrix N N ℂ)) (((strand m x e 0 : Uni N) : Matrix N N ℂ) - 1)
  rw [sub_add_sub_cancel] at this
  rw [knit]
  linarith only [this,k,k',o]

end

end
end Theory.WilsonBump
