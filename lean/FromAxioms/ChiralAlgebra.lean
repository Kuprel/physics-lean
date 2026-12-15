import FromAxioms.Links

/-!
# From neutral tests to the whole chiral anomaly tensor

A grading Γ distinguishes the two chiralities and commutes with the
generators. In a basis of definite charges the mixed trace and symmetric
cubic tensor are determined by their restriction to generators of charge
zero. This includes neutral triples of charged generators whose three
charges sum to zero. The proof uses closure under commutators.
-/
namespace FromAxioms.ChiralAlgebra
open Matrix
noncomputable section

abbrev Mat (K : Type*) := Matrix K K ℂ
variable {K N : Type*} [Fintype K] [DecidableEq K]
    (Γ : Mat K)

def bracket (A B : Mat K) := A*B - B*A
def cubic (A B C : Mat K) := (Γ * (A*B*C + A*C*B)).trace

omit [DecidableEq K] in
theorem last (A B C : Mat K) : cubic Γ A B C = cubic Γ A C B := by
  rw [cubic,cubic,add_comm]

omit [DecidableEq K] in
theorem cycle (A B C : Mat K) (hb : B*Γ = Γ*B) (hc : C*Γ = Γ*C) :
    cubic Γ A B C = cubic Γ C A B := by
  have ht (X Y : Mat K) (hx : X*Γ = Γ*X) :
      (Γ * (Y*X)).trace = (Γ * (X*Y)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,hx,Matrix.mul_assoc]
  simp only [cubic,Matrix.mul_add,trace_add]
  rw [ht C (A*B) hc,ht B (A*C) hb]
  rw [Matrix.mul_assoc C,← Matrix.mul_assoc B]
  rw [show (Γ * (B*A*C)).trace = (Γ * (C*B*A)).trace from
    (ht C (B*A) hc).trans (by rw [Matrix.mul_assoc])]

private theorem invariant (X A B C : Mat K) (hx : X*Γ = Γ*X) :
    cubic Γ (bracket X A) B C + cubic Γ A (bracket X B) C +
      cubic Γ A B (bracket X C) = 0 := by
  have ht (Y : Mat K) : (Γ * bracket X Y).trace = 0 := by
    rw [bracket,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← hx,Matrix.mul_assoc,
      trace_mul_comm,Matrix.mul_assoc,sub_self]
  unfold cubic
  rw [← trace_add,← trace_add,← Matrix.mul_add,← Matrix.mul_add]
  have he := ht (A*B*C + A*C*B)
  convert he using 3
  unfold bracket
  noncomm_ring

omit [DecidableEq K] in
private theorem first_scalar (z : ℂ) (A B C : Mat K) :
    cubic Γ (z • A) B C = z * cubic Γ A B C := by
  simp only [cubic,Matrix.smul_mul,← smul_add,Matrix.mul_smul,trace_smul,smul_eq_mul]

variable [Fintype N]
omit [DecidableEq K] in
private theorem middle_sum (c : N → ℂ) (T : N → Mat K) (A C : Mat K) :
    cubic Γ A (∑ i, c i • T i) C = ∑ i, c i * cubic Γ A (T i) C := by
  simp only [cubic,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.sum_add_distrib,← smul_add,trace_sum,trace_smul,smul_eq_mul]

variable (T : N → Mat K) (f : N → N → N → ℂ) (h : N) (e : N → ℝ)
    (closed : ∀ i j, bracket (T i) (T j) = ∑ k, f i j k • T k)
    (grade : ∀ i, T i * Γ = Γ * T i)
    (charge : ∀ i, bracket (T h) (T i) = (e i : ℂ) • T i)
    (hh : e h = 0)
    (diag : ∀ i j k, e i = 0 → e j = 0 → e k = 0 → cubic Γ (T i) (T j) (T k) = 0)

omit [DecidableEq K] [Fintype N] in
include charge in
private theorem rev (a : N) : bracket (T a) (T h) = (-(e a : ℂ)) • T a := by
  rw [neg_smul,← charge,bracket,bracket,neg_sub]

omit [Fintype N] in
include grade charge hh diag in
private theorem two (a : N) : cubic Γ (T a) (T h) (T h) = 0 := by
  by_cases ha : e a = 0
  · exact diag a h h ha hh hh
  have hz := invariant Γ (T h) (T a) (T h) (T h) (grade h)
  rw [charge,charge,hh,Complex.ofReal_zero,zero_smul,first_scalar] at hz
  have he : (e a : ℂ) * cubic Γ (T a) (T h) (T h) = 0 := by
    simpa only [cubic,Matrix.mul_zero,Matrix.zero_mul,add_zero,trace_zero] using hz
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr ha)

include grade charge hh diag closed in
private theorem one_charged (a b : N) (ha : e a ≠ 0) :
    cubic Γ (T a) (T h) (T b) = 0 := by
  have hz := invariant Γ (T a) (T h) (T h) (T b) (grade a)
  rw [rev T h e charge,first_scalar,last Γ (T h) _ (T b),
    cycle Γ (T h) (T b) _ (grade b) (by
      rw [Matrix.smul_mul,Matrix.mul_smul,grade]),first_scalar,
    closed,last Γ (T h) (T h),middle_sum] at hz
  have hv (i : N) : cubic Γ (T h) (T i) (T h) = 0 := by
    rw [last,cycle Γ _ _ _ (grade h) (grade i)]
    exact two Γ T h e grade charge hh diag i
  simp only [hv,mul_zero,Finset.sum_const_zero,add_zero] at hz
  have he : (e a : ℂ) * cubic Γ (T a) (T h) (T b) = 0 := by linear_combination -hz/2
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr ha)

include grade charge hh diag closed

private theorem one (a b : N) : cubic Γ (T h) (T a) (T b) = 0 := by
  by_cases ha : e a = 0
  · by_cases hb : e b = 0
    · exact diag h a b hh ha hb
    rw [cycle Γ _ _ _ (grade a) (grade b)]
    exact one_charged Γ T f h e closed grade charge hh diag b a hb
  rw [last,cycle Γ _ _ _ (grade b) (grade a)]
  exact one_charged Γ T f h e closed grade charge hh diag a b ha

private theorem charged (a b c : N) (ha : e a ≠ 0) :
    cubic Γ (T a) (T b) (T c) = 0 := by
  have hz := invariant Γ (T a) (T h) (T b) (T c) (grade a)
  rw [rev T h e charge,first_scalar,closed,closed,last Γ (T h) (T b),
    middle_sum,middle_sum] at hz
  simp only [one Γ T f h e closed grade charge hh diag,mul_zero,
    Finset.sum_const_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha))

theorem full (a b c : N) : cubic Γ (T a) (T b) (T c) = 0 := by
  have hh' := charged Γ T f h e closed grade charge hh diag
  by_cases ha : e a = 0
  · by_cases hb : e b = 0
    · by_cases hc : e c = 0
      · exact diag a b c ha hb hc
      rw [cycle Γ _ _ _ (grade b) (grade c)]
      exact hh' c a b hc
    rw [last,cycle Γ _ _ _ (grade c) (grade b)]
    exact hh' b a c hb
  exact hh' a b c ha

omit charge in
/-- A complete anomaly test from absorption data. The inputs test the
linear and cubic anomalies only on the neutral part of the algebra. -/
theorem from_absorption {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (p : Fin 3 → V) (q : V)
    (hq : ∀ n, B (p n) q ≠ 0) (lam : K → ℝ)
    (hT : T h = Matrix.diagonal fun i => (lam i : ℂ))
    (frames : ∀ (a : N) (i j : K) (ε : V) (c : ℝ),
      T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q (ε + c • q) : ℂ)
        = T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q ε : ℂ))
    (linear : ∀ a, e a = 0 → (Γ*T a).trace = 0) :
    (∀ a, (Γ*T a).trace = 0) ∧ (∀ a b c, cubic Γ (T a) (T b) (T c) = 0) := by
  have he := Links.definite_charge_commutator B p q hq T h lam hT e frames
  refine ⟨?_,full Γ T f h e closed grade he hh diag⟩
  intro a
  by_cases ha : e a = 0
  · exact linear a ha
  have ht := congrArg (fun A : Mat K => (Γ*A).trace) (he a)
  simp only [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul] at ht
  rw [← Matrix.mul_assoc,← grade h,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
    sub_self] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha)

end
end FromAxioms.ChiralAlgebra
