import math.WilsonTwistB

/-!
# Terms of the first and of the second order

Let u be a unitary matrix close to 1. `Jet n l δ u L` says that the distance of u from 1 is at
most n δ and that u - 1 is L up to l δ². These statements are closed under products and inverses
(`Jet.mul`, `Jet.inv`), where the terms L add up. The average of matrices u_i with the bounds δ_i
has the mean of the L_i as its term of the first order, and the errors are bounded by the mean of
the squares δ_i² (`Jet.mid`). Paths of links which are close to 1 are treated in `leg_jet` and
`way_off`.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset Matrix Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonBend Theory.WilsonTwist
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The difference from the identity. -/
def off (u : Uni N) : Matrix N N ℂ := (u : Matrix N N ℂ) - 1

theorem off_one : off (1 : Uni N) = 0 := sub_self _

theorem off_sub (u v : Uni N) : off u - off v = (u : Matrix N N ℂ) - v :=
  sub_sub_sub_cancel_right _ _ _

theorem off_mul (u v : Uni N) : off (u * v) = off u + off v + off u * off v := by
  rw [off,off,off,Submonoid.coe_mul]
  noncomm_ring

theorem off_star (u : Uni N) : off u⁻¹ = (off u)ᴴ := by
  rw [off,off,WilsonCayley.coe_inv,conjTranspose_sub,conjTranspose_one]

theorem off_inv (u : Uni N) : off u⁻¹ + off u = -((off u)ᴴ * off u) := by
  have k := star_mul_coe u
  have e : ((u : Matrix N N ℂ)ᴴ - 1) * ((u : Matrix N N ℂ) - 1) =
      (u : Matrix N N ℂ)ᴴ * (u : Matrix N N ℂ) - (u : Matrix N N ℂ)ᴴ - (u : Matrix N N ℂ) + 1 := by
    noncomm_ring
  rw [off_star,off,conjTranspose_sub,conjTranspose_one,e,k]
  abel

theorem norm_off_mul (u v : Uni N) : ‖off (u * v)‖ ≤ ‖off u‖ + ‖off v‖ := norm_mul_sub_one u v

theorem norm_off_inv (u : Uni N) : ‖off u⁻¹‖ = ‖off u‖ := norm_inv_sub_one u

theorem norm_off_conj (u v : Uni N) : ‖off (v * u * v⁻¹)‖ = ‖off u‖ := norm_conj_sub_one u v

theorem off_inv_near (u : Uni N) : ‖off u⁻¹ + off u‖ ≤ ‖off u‖^2 := by
  rw [off_inv,norm_neg,pow_two]
  refine (norm_mul_le _ _).trans_eq ?_
  rw [frobenius_norm_conjTranspose]

theorem off_conj (u v : Uni N) :
    off (v * u * v⁻¹) = (v : Matrix N N ℂ) * off u * (v : Matrix N N ℂ)ᴴ := by
  rw [off,off,Submonoid.coe_mul,Submonoid.coe_mul,WilsonCayley.coe_inv,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,coe_mul_star]

/-- The conjugation by a matrix close to 1 changes a matrix close to 1 only to the second order. -/
theorem off_conj_near (u w : Uni N) : ‖off (w⁻¹ * u * w) - off u‖ ≤ 2 * ‖off w‖ * ‖off u‖ := by
  have k := star_mul_coe w
  have e : off (w⁻¹ * u * w) - off u =
      (w : Matrix N N ℂ)ᴴ * (off u * off w - off w * off u) := by
    have r : off u * off w - off w * off u =
        (u : Matrix N N ℂ) * w - (w : Matrix N N ℂ) * u := by
      rw [off,off]
      noncomm_ring
    rw [r,off_sub,Submonoid.coe_mul,Submonoid.coe_mul,WilsonCayley.coe_inv,Matrix.mul_sub,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.one_mul]
  rw [e,norm_star_mul]
  have a := norm_mul_le (off u) (off w)
  have b := norm_mul_le (off w) (off u)
  have c := norm_sub_le (off u * off w) (off w * off u)
  linarith only [a,b,c]

/-- A matrix between two unitary matrices close to 1. -/
theorem between_near (g g' : Uni N) (D : Matrix N N ℂ) :
    ‖(g : Matrix N N ℂ) * D * (g' : Matrix N N ℂ)ᴴ - D‖ ≤ (‖off g‖ + ‖off g'‖) * ‖D‖ := by
  have e : (g : Matrix N N ℂ) * D * (g' : Matrix N N ℂ)ᴴ - D =
      off g * D * (g' : Matrix N N ℂ)ᴴ + D * (off g')ᴴ := by
    rw [off,off,conjTranspose_sub,conjTranspose_one]
    noncomm_ring
  have a := norm_mul_le (off g) D
  have b := norm_mul_le D (off g')ᴴ
  rw [frobenius_norm_conjTranspose] at b
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul_star]
  linarith only [a,b]

/-! ## The first order -/

/-- The distance of u from 1 is at most n δ, and u - 1 is L up to l δ². -/
structure Jet (n l δ : ℝ) (u : Uni N) (L : Matrix N N ℂ) : Prop where
  size : ‖off u‖ ≤ n * δ
  line : ‖off u - L‖ ≤ l * δ^2

namespace Jet
variable {n l n' l' δ δ' : ℝ} {u v : Uni N} {L L' : Matrix N N ℂ}

theorem self (h : ‖off u‖ ≤ n * δ) : Jet n 0 δ u (off u) := ⟨h,by rw [sub_self,norm_zero,zero_mul]⟩

theorem mono (h : Jet n l δ u L) (δ0 : 0 ≤ δ) (hn : n ≤ n') (hl : l ≤ l') : Jet n' l' δ u L :=
  ⟨h.size.trans (mul_le_mul_of_nonneg_right hn δ0),
    h.line.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg δ))⟩

theorem wider (h : Jet n l δ u L) (δ0 : 0 ≤ δ) (hδ : δ ≤ δ') (n0 : 0 ≤ n) (l0 : 0 ≤ l) :
    Jet n l δ' u L :=
  ⟨h.size.trans (mul_le_mul_of_nonneg_left hδ n0),
    h.line.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0 hδ 2) l0)⟩

theorem mul (h : Jet n l δ u L) (k : Jet n' l' δ v L') :
    Jet (n+n') (l+l'+n*n') δ (u * v) (L + L') := by
  refine ⟨(norm_off_mul u v).trans ((add_le_add h.size k.size).trans_eq (by ring)),?_⟩
  have e : off (u * v) - (L + L') = (off u - L) + (off v - L') + off u * off v := by
    rw [off_mul]
    abel
  have a := (norm_mul_le (off u) (off v)).trans
    (mul_le_mul h.size k.size (norm_nonneg _) ((norm_nonneg _).trans h.size))
  rw [e]
  have b := norm_add_le (off u - L + (off v - L')) (off u * off v)
  have c := norm_add_le (off u - L) (off v - L')
  have p := h.line
  have q := k.line
  calc _ ≤ l * δ^2 + l' * δ^2 + n * δ * (n' * δ) := by linarith only [a,b,c,p,q]
    _ = _ := by ring

theorem inv (h : Jet n l δ u L) : Jet n (l+n^2) δ u⁻¹ (-L) := by
  refine ⟨(norm_off_inv u).trans_le h.size,?_⟩
  have e : off u⁻¹ - -L = (off u⁻¹ + off u) - (off u - L) := by abel
  have a := (off_inv_near u).trans (pow_le_pow_left₀ (norm_nonneg _) h.size 2)
  have b := norm_sub_le (off u⁻¹ + off u) (off u - L)
  have p := h.line
  rw [e]
  calc _ ≤ (n * δ)^2 + l * δ^2 := by linarith only [a,b,p]
    _ = _ := by ring

end Jet

/-! ## Averages -/

theorem sq_expect_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, f i^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have c : (0:ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have k := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,div_pow,div_le_div_iff₀ (by positivity) c]
  nlinarith only [k,c]

/-- **The first order of an average is the mean value.** -/
theorem Jet.mid {ι : Type*} {s : Finset ι} {o : ι} (ho : o ∈ s) {δ : ι → ℝ} {ρ : ℝ}
    (δ0 : ∀ i ∈ s, 0 ≤ δ i) (hρ : δ o ≤ ρ) (h2 : 𝔼 i ∈ s, δ i^2 ≤ ρ^2) {n l : ℝ} (n0 : 0 ≤ n)
    (l0 : 0 ≤ l) {u : ι → Uni N} {L : ι → Matrix N N ℂ} (h : ∀ i ∈ s, Jet n l (δ i) (u i) (L i)) :
    Jet (3*n) (8*n^2+l) ρ (WilsonCayley.mid s o u) (𝔼 i ∈ s, L i) := by
  have hs : s.Nonempty := ⟨o,ho⟩
  have ρ0 : 0 ≤ ρ := (δ0 o ho).trans hρ
  have m1 : 𝔼 i ∈ s, δ i ≤ ρ :=
    le_of_sq_le_sq ((sq_expect_le s δ).trans h2) ρ0
  have so := (h o ho).size
  constructor
  · have a := norm_mid_sub (s := s) (o := o) (u := u)
    have b : 𝔼 i ∈ s, ‖(u i : Matrix N N ℂ) - u o‖ ≤ 𝔼 i ∈ s, (n * δ i + n * δ o) := by
      refine expect_le_expect fun i hi => ?_
      rw [← off_sub]
      exact (norm_sub_le _ _).trans (add_le_add (h i hi).size so)
    rw [expect_add_distrib,expect_const hs,← mul_expect] at b
    have c : off (WilsonCayley.mid s o u) =
        ((WilsonCayley.mid s o u : Matrix N N ℂ) - u o) + off (u o) :=
      (sub_add_sub_cancel _ _ _).symm
    have d := norm_add_le ((WilsonCayley.mid s o u : Matrix N N ℂ) - u o) (off (u o))
    rw [c]
    have e1 := mul_le_mul_of_nonneg_left m1 n0
    have e2 := mul_le_mul_of_nonneg_left hρ n0
    linarith only [a,b,d,so,e1,e2]
  · have a := mid_linear (o := o) (u := u) hs
    have b : ‖𝔼 i ∈ s, off (u i) - 𝔼 i ∈ s, L i‖ ≤ l * 𝔼 i ∈ s, δ i^2 := by
      rw [← expect_sub_distrib,mul_expect]
      exact (norm_mean _).trans (expect_le_expect fun i hi => (h i hi).line)
    have c : 𝔼 i ∈ s, ‖(u i : Matrix N N ℂ) - 1‖^2 ≤ n^2 * 𝔼 i ∈ s, δ i^2 := by
      rw [mul_expect]
      refine expect_le_expect fun i hi => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i hi).size 2
    have d : ‖(u o : Matrix N N ℂ) - 1‖^2 ≤ n^2 * ρ^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (so.trans (mul_le_mul_of_nonneg_left hρ n0)) 2
    have e : off (WilsonCayley.mid s o u) - 𝔼 i ∈ s, L i =
        ((WilsonCayley.mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, ((u i : Matrix N N ℂ) - 1)) +
          (𝔼 i ∈ s, off (u i) - 𝔼 i ∈ s, L i) := (sub_add_sub_cancel _ _ _).symm
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have c' := c.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg n))
    have b' := b.trans (mul_le_mul_of_nonneg_left h2 l0)
    linarith only [a,b',c',d]

end

/-! ## Paths -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {z : Cell → Uni N} {v b : Axis → ℤ}
  {c : Axis} {ε : ℝ}

/-- The first order of a straight line. -/
theorem leg_jet (ε0 : 0 ≤ ε) (n : ℕ)
    (h : ∀ k : ℕ, k < n → ‖off (z (v + (k:ℤ) • unit c,c))‖ ≤ ε) :
    Jet n (n^2) ε (leg z v c n) (∑ k ∈ range n, off (z (v + (k:ℤ) • unit c,c))) := by
  induction n with
  | zero =>
    have e : leg z v c ((0:ℕ):ℤ) = 1 := rfl
    rw [e,Finset.sum_range_zero]
    exact ⟨by simp [off_one],by simp [off_one]⟩
  | succ n ih =>
    have a := ih fun k hk => h k (by omega)
    have b := Jet.self (n := 1) (δ := ε) (by rw [one_mul]; exact h n (by omega))
    have e : ((n+1 : ℕ) : ℤ) = (n:ℤ) + 1 := Nat.cast_succ n
    rw [e,leg_succ,Finset.sum_range_succ]
    refine (a.mul b).mono ε0 (by push_cast; exact le_rfl) ?_
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]

theorem leg_off (n : ℤ)
    (h : ∀ t : ℤ, min 0 n ≤ t → t < max 0 n → ‖off (z (v + t • unit c,c))‖ ≤ ε) :
    ‖off (leg z v c n)‖ ≤ |(n:ℝ)| * ε := by
  have key (v : Axis → ℤ) (n : ℕ)
      (h : ∀ k : ℕ, k < n → ‖off (z (v + (k:ℤ) • unit c,c))‖ ≤ ε) :
      ‖off (leg z v c n)‖ ≤ n * ε := by
    rcases n.eq_zero_or_pos with rfl | p
    · have e : leg z v c ((0:ℕ):ℤ) = 1 := rfl
      rw [e,off_one,norm_zero,Nat.cast_zero,zero_mul]
    · exact (leg_jet ((norm_nonneg _).trans (h 0 p)) n h).size
  rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · have a := key v k fun t ht => h t (by omega) (by omega)
    simpa using a
  · have a := key (v - (k:ℤ) • unit c) k fun t ht => by
      have b := h (t-k) (by omega) (by omega)
      rwa [show v + ((t:ℤ)-k) • unit c = v - (k:ℤ) • unit c + (t:ℤ) • unit c by module] at b
    rw [leg_neg,norm_off_inv]
    simpa using a

theorem trek_off {r m : ℕ} (ε0 : 0 ≤ ε) (hb : ∀ i, |b i| ≤ m)
    (h : ∀ v ∈ brick univ r, ∀ c, b c ≠ 0 → ‖off (z (v,c))‖ ≤ ε) (l : List Axis) (nd : l.Nodup)
    {v : Axis → ℤ} (st : Stays univ r v b l) (hv : v ∈ brick univ r) :
    ‖off (trek z b l v)‖ ≤ l.length * (m * ε) := by
  induction l generalizing v with
  | nil => simp [trek,off_one]
  | cons c l ih =>
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
    have i := ih n2 (st.move n1) (st.mem hv)
    have a := leg_off (z := z) (v := v) (c := c) (ε := ε) (b c) fun t t0 t1 =>
      h _ (brick_mid hv (mem_univ c) (st c (by simp)).1 t0 t1.le) c fun k => by
        rw [k] at t0 t1
        simp at t0 t1
        omega
    have q : |((b c : ℤ) : ℝ)| * ε ≤ m * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb c) ε0
    rw [trek,List.length_cons]
    push_cast
    have w := norm_off_mul (leg z v c (b c)) (trek z b l (v + b c • unit c))
    linarith only [w,i,a,q]

/-- A path in a region where all links are close to 1. -/
theorem way_off {r m : ℕ} (ε0 : 0 ≤ ε) (hb : ∀ i, |b i| ≤ m)
    (h : ∀ v ∈ brick univ r, ∀ c, b c ≠ 0 → ‖off (z (v,c))‖ ≤ ε) (hv : v ∈ brick univ r)
    (hv' : v + b ∈ brick univ r) : ‖off (way z v b)‖ ≤ Fintype.card Axis * (m * ε) := by
  have a := trek_off ε0 hb h (List.finRange _) (List.nodup_finRange _) (v := v)
    (fun i _ => ⟨brick_abs hv' i,fun k => absurd (mem_univ i) k⟩) hv
  rw [List.length_finRange] at a
  rw [Fintype.card_fin]
  exact a

end

end
end Theory.WilsonTwistStep
