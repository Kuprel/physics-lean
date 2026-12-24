import math.WilsonUnder
import math.WilsonTriple
/-!
# Three neighbouring configurations, in the normalised norms

Consider unitary matrices E⁰, E⁺, E⁻ which depend on data d and are close to 1, such that E⁺ - E⁰ and E⁻ - E⁰ are
nearly opposite multiples of one skew matrix K. A `Jet` describes them to the second order: E^± - E⁰ is a linear part
up to errors, and the second difference E⁺ + E⁻ - 2E⁰ is the square of the linear part r K plus a further linear part
S. The jets form a group under multiplication, with additive linear parts. All bounds hold for all levels n, a product
costs one level, and the size of the matrices may depend on d. The old module `WilsonTriple` contains the same for the
Frobenius norm and matrices of one size.
-/

set_option autoImplicit false

namespace Theory.WilsonJet
open Finset Theory.WilsonCayley Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonUnder
open scoped Matrix BigOperators
noncomputable section

variable {D : Type*} {N : D → Type} [∀ d, Fintype (N d)] [∀ d, DecidableEq (N d)] [∀ d, Nonempty (N d)]

/-- The direction of the change and the sizes of all errors, as functions of the level. -/
structure Scale (D : Type*) (N : D → Type) [∀ d, Fintype (N d)] [∀ d, DecidableEq (N d)] where
  K : ∀ d, Matrix (N d) (N d) ℂ
  ε : D → ℕ → ℝ
  w : D → ℕ → ℝ
  ρ : D → ℕ → ℝ
  s : D → ℕ → ℝ
  skew : ∀ d, (K d)ᴴ = -K d
  ε0 : ∀ d n, 0 ≤ ε d n
  w0 : ∀ d n, 0 ≤ w d n
  ρ0 : ∀ d n, 0 ≤ ρ d n
  s0 : ∀ d n, 0 ≤ s d n
  εm : ∀ d, Monotone (ε d)
  wm : ∀ d, Monotone (w d)
  ρm : ∀ d, Monotone (ρ d)
  sm : ∀ d, Monotone (s d)
  ρw : ∀ d n, ρ d n ≤ w d n

/-- The linear part of a jet: the multiple of K, the two first differences and the second one. -/
abbrev Lin (N : Type) := ℝ × Matrix N N ℂ × Matrix N N ℂ × Matrix N N ℂ

namespace Scale
variable (A : Scale D N)

/-- The error of the first order. -/
def e1 (d : D) (n : ℕ) : ℝ := A.ε d (n+1) * A.w d (n+1)

/-- The error of the second order. -/
def e2 (d : D) (n : ℕ) : ℝ :=
  A.ε d (n+1) * A.s d (n+1) + A.ε d (n+2) * A.w d (n+2)^2 + A.w d (n+1) * A.ρ d (n+1)

omit [∀ d, Nonempty (N d)] in
theorem e1_nonneg (d : D) (n : ℕ) : 0 ≤ A.e1 d n := mul_nonneg (A.ε0 d _) (A.w0 d _)

omit [∀ d, Nonempty (N d)] in
theorem e2_nonneg (d : D) (n : ℕ) : 0 ≤ A.e2 d n := by
  have a := mul_nonneg (A.ε0 d (n+1)) (A.s0 d (n+1))
  have b := mul_nonneg (A.ε0 d (n+2)) (sq_nonneg (A.w d (n+2)))
  have c := mul_nonneg (A.w0 d (n+1)) (A.ρ0 d (n+1))
  unfold e2
  linarith

omit [∀ d, Nonempty (N d)] in
/-- A second difference times a matrix of size ε. -/
theorem size_ε (d : D) (n : ℕ) : twin (fun d n => A.w d (n+1)^2 + A.s d n) A.ε d n ≤ A.e2 d n := by
  have a := mul_nonneg (A.w0 d (n+1)) (A.ρ0 d (n+1))
  have b := mul_le_mul_of_nonneg_right (A.εm d (n+1).le_succ) (sq_nonneg (A.w d (n+2)))
  change (A.w d (n+2)^2 + A.s d (n+1)) * A.ε d (n+1) ≤ _
  change A.ε d (n+1) * A.w d (n+2)^2 ≤ A.ε d (n+2) * A.w d (n+2)^2 at b
  unfold e2
  linarith only [a,b,mul_comm (A.w d (n+2)^2 + A.s d (n+1)) (A.ε d (n+1)),mul_add (A.ε d (n+1)) (A.w d (n+2)^2)
    (A.s d (n+1))]

omit [∀ d, Nonempty (N d)] in
/-- A first difference times the error of a first difference. -/
theorem cross (d : D) (n : ℕ) : twin A.w (fun d n => A.ρ d n + A.e1 d n) d n ≤ A.e2 d n := by
  have a := mul_nonneg (A.ε0 d (n+1)) (A.s0 d (n+1))
  have b := mul_le_mul_of_nonneg_right (A.wm d (n+1).le_succ) (A.e1_nonneg d (n+1))
  change A.w d (n+1) * (A.ε d (n+2) * A.w d (n+2)) ≤ A.w d (n+2) * (A.ε d (n+2) * A.w d (n+2)) at b
  change A.w d (n+1) * (A.ρ d (n+1) + A.ε d (n+2) * A.w d (n+2)) ≤ _
  unfold e2
  nlinarith only [a,b]

end Scale

/-- Three unitary matrices with their linear part. The bounds d1, d2 and second do not follow from the others, because
the errors e1 and e2 are taken at higher levels. -/
structure Jet (A : Scale D N) (E : ∀ d, Uni (N d) × Uni (N d) × Uni (N d)) (L : ∀ d, Lin (N d)) : Prop where
  n0 : Under (fun d => ((E d).1 : Matrix (N d) (N d) ℂ) - 1) A.ε
  n1 : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - 1) A.ε
  n2 : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - 1) A.ε
  d1 : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)) A.w
  d2 : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)) A.w
  second : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) + ((E d).2.2 : Matrix (N d) (N d) ℂ) -
    (2:ℝ) • ((E d).1 : Matrix (N d) (N d) ℂ)) fun d n => A.w d (n+1)^2 + A.s d n
  p1 : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) - (L d).2.1) A.e1
  p2 : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) - (L d).2.2.1) A.e1
  k : Under (fun d => (L d).1 • A.K d) A.w
  l1 : Under (fun d => (L d).2.1 - (L d).1 • A.K d) A.ρ
  l2 : Under (fun d => (L d).2.2.1 + (L d).1 • A.K d) A.ρ
  b : Under (fun d => (L d).2.2.2) A.s
  q : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) + ((E d).2.2 : Matrix (N d) (N d) ℂ) -
    (2:ℝ) • ((E d).1 : Matrix (N d) (N d) ℂ) - ((L d).1 • A.K d) * ((L d).1 • A.K d) - (L d).2.2.2) A.e2
  h1 : Under (fun d => (L d).2.1 + ((L d).2.1)ᴴ) A.e1
  h2 : Under (fun d => (L d).2.2.1 + ((L d).2.2.1)ᴴ) A.e1
  h3 : Under (fun d => (L d).2.2.2 + ((L d).2.2.2)ᴴ) A.e2

namespace Jet
variable {A : Scale D N} {E F : ∀ d, Uni (N d) × Uni (N d) × Uni (N d)} {L M : ∀ d, Lin (N d)}

/-- The first differences are also bounded by ε. -/
theorem s1 (h : Jet A E L) :
    Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)) A.ε :=
  (h.n1.sub h.n0).congr fun d => by abel

theorem s2 (h : Jet A E L) :
    Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)) A.ε :=
  (h.n2.sub h.n0).congr fun d => by abel

theorem r1 (h : Jet A E L) : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) -
    (L d).1 • A.K d) fun d n => A.ρ d n + A.e1 d n :=
  ((h.p1.mono fun d n => le_add_of_nonneg_left (A.ρ0 d n)).add
    (h.l1.mono fun d n => le_add_of_nonneg_right (A.e1_nonneg d n))).congr fun d => by abel

theorem r2 (h : Jet A E L) : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) +
    (L d).1 • A.K d) fun d n => A.ρ d n + A.e1 d n :=
  ((h.p2.mono fun d n => le_add_of_nonneg_left (A.ρ0 d n)).add
    (h.l2.mono fun d n => le_add_of_nonneg_right (A.e1_nonneg d n))).congr fun d => by abel

theorem one : Jet A (fun _ => 1) fun _ => 0 where
  n0 := (Under.zero _).congr fun d => sub_self (1 : Matrix (N d) (N d) ℂ)
  n1 := (Under.zero _).congr fun d => sub_self (1 : Matrix (N d) (N d) ℂ)
  n2 := (Under.zero _).congr fun d => sub_self (1 : Matrix (N d) (N d) ℂ)
  d1 := (Under.zero _).congr fun d => by simp
  d2 := (Under.zero _).congr fun d => by simp
  second := (Under.zero _).congr fun d => by simp [two_smul]
  p1 := (Under.zero _).congr fun d => by simp
  p2 := (Under.zero _).congr fun d => by simp
  k := (Under.zero _).congr fun d => by simp
  l1 := (Under.zero _).congr fun d => by simp
  l2 := (Under.zero _).congr fun d => by simp
  b := (Under.zero _).congr fun d => by simp
  q := (Under.zero _).congr fun d => by simp [two_smul]
  h1 := (Under.zero _).congr fun d => by simp
  h2 := (Under.zero _).congr fun d => by simp
  h3 := (Under.zero _).congr fun d => by simp

/-- **Products of jets.** The linear parts are added. -/
theorem mul (h : Jet A E L) (g : Jet A F M) : Jet A (fun d => E d * F d) fun d => L d + M d := by
  have near {u v : ∀ d, Uni (N d)} (hu : Under (fun d => (u d : Matrix (N d) (N d) ℂ) - 1) A.ε)
      (hv : Under (fun d => (v d : Matrix (N d) (N d) ℂ) - 1) A.ε) :
      Under (fun d => ((u d * v d : Uni (N d)) : Matrix (N d) (N d) ℂ) - 1) A.ε := by
    obtain ⟨C,hC,a⟩ := hu
    obtain ⟨B,hB,b⟩ := hv
    refine ⟨C+B,add_nonneg hC hB,fun d n => (level_mul_sub_one n _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (a d n) (b d n)
  have com (d : D) : ((M d).1 • A.K d) * ((L d).1 • A.K d) = ((L d).1 • A.K d) * ((M d).1 • A.K d) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  have w_ε (d : D) (n : ℕ) : twin A.w A.ε d n ≤ A.e1 d n := (mul_comm _ _).le
  have ε_w (d : D) (n : ℕ) : twin A.ε A.w d n ≤ A.e1 d n := le_rfl
  have sq_w (d : D) (n : ℕ) : twin A.w A.w d n ≤ A.w d (n+1)^2 + A.s d n := by
    have := A.s0 d n
    unfold twin
    nlinarith only [this]
  have c1 := (h.r1.mul g.d1).mono (o' := A.e2) fun d n => (mul_comm _ _).trans_le (A.cross d n)
  have c2 := (h.k.mul g.r1).mono (o' := A.e2) A.cross
  have c3 := (h.r2.mul g.d2).mono (o' := A.e2) fun d n => (mul_comm _ _).trans_le (A.cross d n)
  have c4 := (h.k.mul g.r2).mono (o' := A.e2) A.cross
  have x1 := (h.second.mul g.n0).mono (o' := A.e2) A.size_ε
  have x2 := (h.n0.mul g.second).mono (o' := A.e2) fun d n => (mul_comm _ _).trans_le (A.size_ε d n)
  exact {
    n0 := near h.n0 g.n0
    n1 := near h.n1 g.n1
    n2 := near h.n2 g.n2
    d1 := ((h.d1.mul_top fun d => top_unitary (F d).2.1).add (g.d1.top_mul fun d => top_unitary (E d).1)).congr
      fun d => by
        change ((E d).2.1 : Matrix (N d) (N d) ℂ) * ((F d).2.1 : Matrix (N d) (N d) ℂ) -
          ((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ) = _
        noncomm_ring
    d2 := ((h.d2.mul_top fun d => top_unitary (F d).2.2).add (g.d2.top_mul fun d => top_unitary (E d).1)).congr
      fun d => by
        change ((E d).2.2 : Matrix (N d) (N d) ℂ) * ((F d).2.2 : Matrix (N d) (N d) ℂ) -
          ((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ) = _
        noncomm_ring
    second := (((h.second.mul_top fun d => top_unitary (F d).1).add
      (g.second.top_mul fun d => top_unitary (E d).1)).add (((h.d1.mul g.d1).mono sq_w).add
        ((h.d2.mul g.d2).mono sq_w))).congr fun d => by
          change ((E d).2.1 : Matrix (N d) (N d) ℂ) * ((F d).2.1 : Matrix (N d) (N d) ℂ) +
            ((E d).2.2 : Matrix (N d) (N d) ℂ) * ((F d).2.2 : Matrix (N d) (N d) ℂ) -
              (2:ℝ) • (((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ)) = _
          simp only [two_smul]
          noncomm_ring
    p1 := (((h.p1.add g.p1).add ((h.d1.mul g.n1).mono w_ε)).add ((h.n0.mul g.d1).mono ε_w)).congr
      fun d => by
        change ((E d).2.1 : Matrix (N d) (N d) ℂ) * ((F d).2.1 : Matrix (N d) (N d) ℂ) -
          ((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ) -
          ((L d).2.1 + (M d).2.1) = _
        noncomm_ring
    p2 := (((h.p2.add g.p2).add ((h.d2.mul g.n2).mono w_ε)).add ((h.n0.mul g.d2).mono ε_w)).congr
      fun d => by
        change ((E d).2.2 : Matrix (N d) (N d) ℂ) * ((F d).2.2 : Matrix (N d) (N d) ℂ) -
          ((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ) -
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
      change ((E d).2.1 : Matrix (N d) (N d) ℂ) * ((F d).2.1 : Matrix (N d) (N d) ℂ) +
        ((E d).2.2 : Matrix (N d) (N d) ℂ) * ((F d).2.2 : Matrix (N d) (N d) ℂ) -
        (2:ℝ) • (((E d).1 : Matrix (N d) (N d) ℂ) * ((F d).1 : Matrix (N d) (N d) ℂ)) - (((L d).1 + (M d).1) • A.K d) *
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

/-- **Inverses of jets.** The linear part changes its sign. -/
theorem inv (h : Jet A E L) : Jet A (fun d => (E d)⁻¹) fun d => -L d := by
  have near {u : ∀ d, Uni (N d)} (hu : Under (fun d => (u d : Matrix (N d) (N d) ℂ) - 1) A.ε) :
      Under (fun d => (((u d)⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - 1) A.ε := by
    obtain ⟨C,hC,a⟩ := hu
    exact ⟨C,hC,fun d n => (level_inv_sub_one n _).trans_le (a d n)⟩
  have sq (d : D) : (((L d).1 • A.K d) * ((L d).1 • A.K d))ᴴ =
      ((L d).1 • A.K d) * ((L d).1 • A.K d) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,A.skew d]
    simp
  exact {
    n0 := near h.n0
    n1 := near h.n1
    n2 := near h.n2
    d1 := h.d1.star.congr fun d => by
      change (((E d).2.1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_sub]
    d2 := h.d2.star.congr fun d => by
      change (((E d).2.2⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_sub]
    second := h.second.star.congr fun d => by
      change (((E d).2.1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) + (((E d).2.2⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) -
        (2:ℝ) • (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,WilsonCayley.coe_inv]
      simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,two_smul]
    p1 := ((h.p1.star).add h.h1).congr fun d => by
      change (((E d).2.1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) -
        -(L d).2.1 = _
      rw [WilsonCayley.coe_inv,WilsonCayley.coe_inv,Matrix.conjTranspose_sub,Matrix.conjTranspose_sub]
      abel
    p2 := ((h.p2.star).add h.h2).congr fun d => by
      change (((E d).2.2⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) -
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
    q := ((h.q.star).add h.h3).congr fun d => by
      change (((E d).2.1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) + (((E d).2.2⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) -
        (2:ℝ) • (((E d).1⁻¹ : Uni (N d)) : Matrix (N d) (N d) ℂ) - ((-(L d).1) • A.K d) *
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

end Jet

end
end Theory.WilsonJet
