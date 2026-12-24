import math.WilsonCayley
import math.WilsonUpTo

/-!
# Three neighbouring configurations

Consider unitary matrices E⁰, E⁺, E⁻ which depend on a parameter d and are close to 1, such that
E⁺ - E⁰ and E⁻ - E⁰ are nearly opposite multiples of one skew matrix K. A `Jet` describes them to
the second order: E^± - E⁰ is a linear part up to errors, and the second difference E⁺ + E⁻ - 2E⁰
is the square of the linear part r K plus a further linear part S. The point is that there are no
other terms of the second order, because all first differences are multiples of the same matrix.
The jets form a group under multiplication (`jets`), with additive linear parts, and they are
closed under averages of unitary matrices (`Jet.mid`).
-/

set_option autoImplicit false

namespace Theory.WilsonTriple
open Finset Theory.WilsonCayley Theory.WilsonUpTo
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable {D : Type*} {N : Type} [Fintype N] [DecidableEq N]

/-- The direction of the change and the sizes of all errors. -/
structure Scale (D : Type*) (N : Type) [Fintype N] [DecidableEq N] where
  K : D → Matrix N N ℂ
  ε : D → ℝ
  w : D → ℝ
  ρ : D → ℝ
  s : D → ℝ
  skew : ∀ d, (K d)ᴴ = -K d
  ε0 : ∀ d, 0 ≤ ε d
  w0 : ∀ d, 0 ≤ w d
  ρ0 : ∀ d, 0 ≤ ρ d
  s0 : ∀ d, 0 ≤ s d
  bound : ℝ
  bound0 : 0 ≤ bound
  ε1 : ∀ d, ε d ≤ bound
  w1 : ∀ d, w d ≤ bound
  ρ1 : ∀ d, ρ d ≤ bound * w d

/-- The linear part of a jet: the multiple of K, the two first differences and the second one. -/
abbrev Lin (N : Type) := ℝ × Matrix N N ℂ × Matrix N N ℂ × Matrix N N ℂ

namespace Scale
variable (A : Scale D N)

/-- The error of the first order. -/
def e1 (d : D) : ℝ := A.ε d * A.w d

/-- The error of the second order. -/
def e2 (d : D) : ℝ := A.ε d * A.s d + A.ε d * A.w d^2 + A.w d * A.ρ d + A.w d^3

theorem e1_nonneg (d : D) : 0 ≤ A.e1 d := mul_nonneg (A.ε0 d) (A.w0 d)

theorem e2_nonneg (d : D) : 0 ≤ A.e2 d := by
  have a := A.ε0 d
  have b := A.w0 d
  have c := A.ρ0 d
  have e := A.s0 d
  unfold e2
  positivity

theorem e1_w : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, A.e1 d ≤ C * A.w d :=
  ⟨A.bound,A.bound0,fun d => mul_le_mul_of_nonneg_right (A.ε1 d) (A.w0 d)⟩

theorem ρ_w : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, A.ρ d ≤ C * A.w d := ⟨A.bound,A.bound0,A.ρ1⟩

theorem e2_size : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, A.e2 d ≤ C * (A.w d^2 + A.s d) := by
  refine ⟨3 * A.bound,mul_nonneg (by norm_num) A.bound0,fun d => ?_⟩
  have a := mul_le_mul_of_nonneg_right (A.ε1 d) (A.s0 d)
  have b := mul_le_mul_of_nonneg_right (A.ε1 d) (sq_nonneg (A.w d))
  have c := mul_le_mul_of_nonneg_left (A.ρ1 d) (A.w0 d)
  have e := mul_le_mul_of_nonneg_right (A.w1 d) (sq_nonneg (A.w d))
  have f := mul_nonneg A.bound0 (A.s0 d)
  unfold e2
  nlinarith only [a,b,c,e,f]

theorem size_ε (d : D) : (A.w d^2 + A.s d) * A.ε d ≤ A.e2 d := by
  have a := mul_nonneg (A.w0 d) (A.ρ0 d)
  have b := pow_nonneg (A.w0 d) 3
  unfold e2
  linarith only [a,b,mul_comm (A.w d^2 + A.s d) (A.ε d)]

theorem cross (d : D) : A.w d * (A.ρ d + A.e1 d) ≤ A.e2 d := by
  have a := mul_nonneg (A.ε0 d) (A.s0 d)
  have b := pow_nonneg (A.w0 d) 3
  unfold e2 e1
  nlinarith only [a,b]

end Scale

omit [DecidableEq N] in
theorem up_star {f : D → Matrix N N ℂ} {g : D → ℝ} (h : UpTo f g) : UpTo (fun d => (f d)ᴴ) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d => (Matrix.frobenius_norm_conjTranspose _).trans_le (h d)⟩

/-- Three unitary matrices with their linear part. -/
structure Jet (A : Scale D N) (E : D → Uni N × Uni N × Uni N) (L : D → Lin N) : Prop where
  n0 : UpTo (fun d => ((E d).1 : Matrix N N ℂ) - 1) A.ε
  n1 : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - 1) A.ε
  n2 : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - 1) A.ε
  p1 : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - (E d).1 - (L d).2.1) A.e1
  p2 : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - (E d).1 - (L d).2.2.1) A.e1
  k : UpTo (fun d => (L d).1 • A.K d) A.w
  l1 : UpTo (fun d => (L d).2.1 - (L d).1 • A.K d) A.ρ
  l2 : UpTo (fun d => (L d).2.2.1 + (L d).1 • A.K d) A.ρ
  b : UpTo (fun d => (L d).2.2.2) A.s
  q : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) + (E d).2.2 - (2:ℝ) • ((E d).1 : Matrix N N ℂ) -
    ((L d).1 • A.K d) * ((L d).1 • A.K d) - (L d).2.2.2) A.e2
  h1 : UpTo (fun d => (L d).2.1 + ((L d).2.1)ᴴ) A.e1
  h2 : UpTo (fun d => (L d).2.2.1 + ((L d).2.2.1)ᴴ) A.e1
  h3 : UpTo (fun d => (L d).2.2.2 + ((L d).2.2.2)ᴴ) A.e2

namespace Jet
variable {A : Scale D N} {E F : D → Uni N × Uni N × Uni N} {L M : D → Lin N}

theorem d1 (h : Jet A E L) : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - (E d).1) A.w :=
  (((h.p1.trans A.e1_w).add (h.l1.trans A.ρ_w)).add h.k).congr fun d => by abel

theorem d2 (h : Jet A E L) : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - (E d).1) A.w :=
  (((h.p2.trans A.e1_w).add (h.l2.trans A.ρ_w)).sub h.k).congr fun d => by abel

theorem r1 (h : Jet A E L) : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - (E d).1 -
    (L d).1 • A.K d) fun d => A.ρ d + A.e1 d :=
  ((h.p1.mono fun d => le_add_of_nonneg_left (A.ρ0 d)).add
    (h.l1.mono fun d => le_add_of_nonneg_right (A.e1_nonneg d))).congr fun d => by abel

theorem r2 (h : Jet A E L) : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - (E d).1 +
    (L d).1 • A.K d) fun d => A.ρ d + A.e1 d :=
  ((h.p2.mono fun d => le_add_of_nonneg_left (A.ρ0 d)).add
    (h.l2.mono fun d => le_add_of_nonneg_right (A.e1_nonneg d))).congr fun d => by abel

theorem second (h : Jet A E L) : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) + (E d).2.2 -
    (2:ℝ) • ((E d).1 : Matrix N N ℂ)) fun d => A.w d^2 + A.s d :=
  (((h.q.trans A.e2_size).add ((h.k.mul h.k).mono (g₂ := fun d => A.w d^2 + A.s d) fun d => by
    have := A.s0 d
    nlinarith only [this])).add (h.b.mono fun d => le_add_of_nonneg_left (sq_nonneg _))).congr
      fun d => by abel

theorem one : Jet A (fun _ => 1) fun _ => 0 where
  n0 := (UpTo.zero _).congr fun d => sub_self (1 : Matrix N N ℂ)
  n1 := (UpTo.zero _).congr fun d => sub_self (1 : Matrix N N ℂ)
  n2 := (UpTo.zero _).congr fun d => sub_self (1 : Matrix N N ℂ)
  p1 := (UpTo.zero _).congr fun d => by simp
  p2 := (UpTo.zero _).congr fun d => by simp
  k := (UpTo.zero _).congr fun d => by simp
  l1 := (UpTo.zero _).congr fun d => by simp
  l2 := (UpTo.zero _).congr fun d => by simp
  b := (UpTo.zero _).congr fun d => by simp
  q := (UpTo.zero _).congr fun d => by simp [two_smul]
  h1 := (UpTo.zero _).congr fun d => by simp
  h2 := (UpTo.zero _).congr fun d => by simp
  h3 := (UpTo.zero _).congr fun d => by simp

theorem mul (h : Jet A E L) (g : Jet A F M) : Jet A (fun d => E d * F d) fun d => L d + M d := by
  have near {u v : D → Uni N} (hu : UpTo (fun d => (u d : Matrix N N ℂ) - 1) A.ε)
      (hv : UpTo (fun d => (v d : Matrix N N ℂ) - 1) A.ε) :
      UpTo (fun d => ((u d * v d : Uni N) : Matrix N N ℂ) - 1) A.ε := by
    obtain ⟨C,hC,a⟩ := hu
    obtain ⟨B,hB,b⟩ := hv
    refine ⟨C+B,add_nonneg hC hB,fun d => (norm_mul_sub_one _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (a d) (b d)
  have com (d : D) : ((M d).1 • A.K d) * ((L d).1 • A.K d) = ((L d).1 • A.K d) * ((M d).1 • A.K d) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  have w_ε (d : D) : A.w d * A.ε d ≤ A.e1 d := (mul_comm _ _).le
  have ε_w (d : D) : A.ε d * A.w d ≤ A.e1 d := le_rfl
  have c1 := (h.r1.mul g.d1).mono (g₂ := A.e2) fun d => (mul_comm _ _).trans_le (A.cross d)
  have c2 := (h.k.mul g.r1).mono (g₂ := A.e2) A.cross
  have c3 := (h.r2.mul g.d2).mono (g₂ := A.e2) fun d => (mul_comm _ _).trans_le (A.cross d)
  have c4 := (h.k.mul g.r2).mono (g₂ := A.e2) A.cross
  have x1 := (h.second.mul g.n0).mono (g₂ := A.e2) A.size_ε
  have x2 := (h.n0.mul g.second).mono (g₂ := A.e2) fun d => (mul_comm _ _).trans_le (A.size_ε d)
  exact {
    n0 := near h.n0 g.n0
    n1 := near h.n1 g.n1
    n2 := near h.n2 g.n2
    p1 := (((h.p1.add g.p1).add ((h.d1.mul g.n1).mono w_ε)).add ((h.n0.mul g.d1).mono ε_w)).congr
      fun d => by
        change ((E d).2.1 : Matrix N N ℂ) * (F d).2.1 - ((E d).1 : Matrix N N ℂ) * (F d).1 -
          ((L d).2.1 + (M d).2.1) = _
        noncomm_ring
    p2 := (((h.p2.add g.p2).add ((h.d2.mul g.n2).mono w_ε)).add ((h.n0.mul g.d2).mono ε_w)).congr
      fun d => by
        change ((E d).2.2 : Matrix N N ℂ) * (F d).2.2 - ((E d).1 : Matrix N N ℂ) * (F d).1 -
          ((L d).2.2.1 + (M d).2.2.1) = _
        noncomm_ring
    k := (h.k.add g.k).congr fun d => add_smul _ _ _
    l1 := (h.l1.add g.l1).congr fun d => by
      change (L d).2.1 + (M d).2.1 - ((L d).1 + (M d).1) • A.K d = _
      rw [add_smul]
      abel
    l2 := (h.l2.add g.l2).congr fun d => by
      change (L d).2.2.1 + (M d).2.2.1 + ((L d).1 + (M d).1) • A.K d = _
      rw [add_smul]
      abel
    b := h.b.add g.b
    q := (((((h.q.add g.q).add x1).add x2).add (c1.add c2)).add (c3.sub c4)).congr fun d => by
      change ((E d).2.1 : Matrix N N ℂ) * (F d).2.1 + ((E d).2.2 : Matrix N N ℂ) * (F d).2.2 -
        (2:ℝ) • (((E d).1 : Matrix N N ℂ) * (F d).1) - (((L d).1 + (M d).1) • A.K d) *
          (((L d).1 + (M d).1) • A.K d) - ((L d).2.2.2 + (M d).2.2.2) = _
      rw [add_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,com d]
      simp only [two_smul]
      noncomm_ring
    h1 := (h.h1.add g.h1).congr fun d => by
      change (L d).2.1 + (M d).2.1 + ((L d).2.1 + (M d).2.1)ᴴ = _
      rw [Matrix.conjTranspose_add]
      abel
    h2 := (h.h2.add g.h2).congr fun d => by
      change (L d).2.2.1 + (M d).2.2.1 + ((L d).2.2.1 + (M d).2.2.1)ᴴ = _
      rw [Matrix.conjTranspose_add]
      abel
    h3 := (h.h3.add g.h3).congr fun d => by
      change (L d).2.2.2 + (M d).2.2.2 + ((L d).2.2.2 + (M d).2.2.2)ᴴ = _
      rw [Matrix.conjTranspose_add]
      abel }

theorem inv (h : Jet A E L) : Jet A (fun d => (E d)⁻¹) fun d => -L d := by
  have near {u : D → Uni N} (hu : UpTo (fun d => (u d : Matrix N N ℂ) - 1) A.ε) :
      UpTo (fun d => (((u d)⁻¹ : Uni N) : Matrix N N ℂ) - 1) A.ε := by
    obtain ⟨C,hC,a⟩ := hu
    exact ⟨C,hC,fun d => (norm_inv_sub_one _).trans_le (a d)⟩
  have sq (d : D) : (((L d).1 • A.K d) * ((L d).1 • A.K d))ᴴ =
      ((L d).1 • A.K d) * ((L d).1 • A.K d) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,A.skew d]
    simp
  exact {
    n0 := near h.n0
    n1 := near h.n1
    n2 := near h.n2
    p1 := ((up_star h.p1).add h.h1).congr fun d => by
      change (((E d).2.1⁻¹ : Uni N) : Matrix N N ℂ) - (((E d).1⁻¹ : Uni N) : Matrix N N ℂ) -
        -(L d).2.1 = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_sub,Matrix.conjTranspose_sub]
      abel
    p2 := ((up_star h.p2).add h.h2).congr fun d => by
      change (((E d).2.2⁻¹ : Uni N) : Matrix N N ℂ) - (((E d).1⁻¹ : Uni N) : Matrix N N ℂ) -
        -(L d).2.2.1 = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_sub,Matrix.conjTranspose_sub]
      abel
    k := h.k.neg.congr fun d => neg_smul _ _
    l1 := h.l1.neg.congr fun d => by
      change -(L d).2.1 - (-(L d).1) • A.K d = _
      rw [neg_smul]
      abel
    l2 := h.l2.neg.congr fun d => by
      change -(L d).2.2.1 + (-(L d).1) • A.K d = _
      rw [neg_smul]
      abel
    b := h.b.neg
    q := ((up_star h.q).add h.h3).congr fun d => by
      change (((E d).2.1⁻¹ : Uni N) : Matrix N N ℂ) + (((E d).2.2⁻¹ : Uni N) : Matrix N N ℂ) -
        (2:ℝ) • (((E d).1⁻¹ : Uni N) : Matrix N N ℂ) - ((-(L d).1) • A.K d) *
          ((-(L d).1) • A.K d) - -(L d).2.2.2 = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,WilsonCayley.coe_inv,neg_smul,neg_mul_neg]
      simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,sq d,two_smul]
      abel
    h1 := h.h1.neg.congr fun d => by
      change -(L d).2.1 + (-(L d).2.1)ᴴ = _
      rw [Matrix.conjTranspose_neg]
      abel
    h2 := h.h2.neg.congr fun d => by
      change -(L d).2.2.1 + (-(L d).2.2.1)ᴴ = _
      rw [Matrix.conjTranspose_neg]
      abel
    h3 := h.h3.neg.congr fun d => by
      change -(L d).2.2.2 + (-(L d).2.2.2)ᴴ = _
      rw [Matrix.conjTranspose_neg]
      abel }

/-! ## Averages -/

variable {ι : Type*} {s : Finset ι} {E' : ι → D → Uni N × Uni N × Uni N} {L' : ι → D → Lin N}

/-- The unitary average of three unitary matrices each. -/
def cay3 (s : Finset ι) (E' : ι → D → Uni N × Uni N × Uni N) (d : D) : Uni N × Uni N × Uni N :=
  (cay (𝔼 i ∈ s, ((E' i d).1 : Matrix N N ℂ)),cay (𝔼 i ∈ s, ((E' i d).2.1 : Matrix N N ℂ)),
    cay (𝔼 i ∈ s, ((E' i d).2.2 : Matrix N N ℂ)))

end Jet

end
end Theory.WilsonTriple
