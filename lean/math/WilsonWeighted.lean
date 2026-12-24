import math.WilsonFrames

/-!
# A symmetric operator with a small antisymmetric part

Let S be a symmetric and A an antisymmetric operator on a semidefinite form, with the bounds s ≥ 1
and a. The operator S + A can exceed s in the first order of a, but its square is at most
s² + 5a² (`two_steps`), because the part SA + AS of first order is again antisymmetric. So T steps
cost at most the factor (s+a)(s²+5a²)^(T/2) (`weighted`).
-/

set_option autoImplicit false

namespace Theory.WilsonWeighted
open Theory.WilsonFrames Filter
open scoped InnerProductSpace
noncomputable section

section
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {S A : V →ₗ[ℝ] V} {s a : ℝ}

/-- **Two steps.** There is no term of first order in a. -/
theorem two_steps (hS : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ) (hA : ∀ x y, ⟪A x,y⟫_ℝ = -⟪x,A y⟫_ℝ)
    (s0 : 0 ≤ s) (a0 : 0 ≤ a) (bS : ∀ x, ‖S x‖ ≤ s * ‖x‖) (bA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (x : V) :
    ‖(S+A) ((S+A) x)‖ ≤ (s^2 + 5*a^2) * ‖x‖ := by
  let y := S (S x)
  let D := S (A x) + A (S x)
  have e : (S+A) ((S+A) x) = (y + D) + A (A x) := by
    simp only [LinearMap.add_apply,map_add,y,D]
    abel
  have d0 : ⟪x,D⟫_ℝ = 0 := by
    have h := hA x (S x)
    rw [real_inner_comm] at h
    simp only [D,inner_add_right]
    rw [← hS,h]
    ring
  have X0 := norm_nonneg x
  have d1 : ‖D‖ ≤ 2*s*a*‖x‖ := by
    have h1 := (bS (A x)).trans (mul_le_mul_of_nonneg_left (bA x) s0)
    have h2 := (bA (S x)).trans (mul_le_mul_of_nonneg_left (bS x) a0)
    refine (norm_add_le _ _).trans ?_
    linarith only [h1,h2]
  have p : ‖y‖^2 ≤ s^2 * ⟪y,x⟫_ℝ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (bS (S x)) 2
    have k : ⟪y,x⟫_ℝ = ‖S x‖^2 := by
      simp only [y]
      rw [hS,real_inner_self_eq_norm_sq]
    rw [k,← mul_pow]
    exact h
  have c : ⟪y,D⟫_ℝ ≤ ‖y - s^2 • x‖ * ‖D‖ := by
    have h := real_inner_le_norm (y - s^2 • x) D
    rwa [inner_sub_left,inner_smul_left,d0,mul_zero,sub_zero] at h
  have q : ‖y - s^2 • x‖^2 = ‖y‖^2 - 2 * (s^2 * ⟪y,x⟫_ℝ) + (s^2 * ‖x‖)^2 := by
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_of_nonneg (sq_nonneg s)]
  have m : ‖y + D‖ ≤ (s^2 + 4*a^2) * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_add_sq_real]
    have d2 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    nlinarith only [c,q,p,d2,sq_nonneg (‖y - s^2 • x‖ - ‖D‖),sq_nonneg (a^2 * ‖x‖)]
  have l := (bA (A x)).trans (mul_le_mul_of_nonneg_left (bA x) a0)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith only [m,l]

/-- **Many steps.** -/
theorem many_steps (hS : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ) (hA : ∀ x y, ⟪A x,y⟫_ℝ = -⟪x,A y⟫_ℝ)
    (s1 : 1 ≤ s) (a0 : 0 ≤ a) (bS : ∀ x, ‖S x‖ ≤ s * ‖x‖) (bA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (x : V)
    (T : ℕ) : ‖((S+A)^T) x‖ ≤ (s+a) * (s^2 + 5*a^2)^(T/2) * ‖x‖ := by
  have s0 : 0 ≤ s := zero_le_one.trans s1
  have X0 := norm_nonneg x
  induction T using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,Nat.zero_div,mul_one]
    nlinarith only [s1,a0,X0]
  | one =>
    simp only [pow_one,show 1/2 = 0 from rfl,pow_zero,mul_one,LinearMap.add_apply]
    refine (norm_add_le _ _).trans ?_
    linarith only [bS x,bA x]
  | more T ih _ =>
    have h := two_steps hS hA s0 a0 bS bA (((S+A)^T) x)
    rw [show (T+2)/2 = T/2+1 by omega,pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    refine h.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    ring

end

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {S A : V →ₗ[ℝ] V}
  {s a : ℝ}

/-- An antisymmetric operator is bounded by its growth. -/
theorem skew_rate (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (hA : ∀ x y, B (A x) y = -B x (A y)) {x : V} {L : ℝ}
    (g : ∀ n : ℕ, B ((A^n) x) ((A^n) x) ≤ L * a^(2*n)) : B (A x) (A x) ≤ a^2 * B x x := by
  have f : Frame B ⊤ (A^2) := ⟨symm,fun x _ => pos x,fun _ _ => trivial,fun x y => by
    simp only [pow_two,Module.End.mul_apply]
    rw [hA,hA,neg_neg]⟩
  have r := f.rate (x := x) trivial (c := a^2) (K := L) (Eventually.of_forall fun n => by
    have h := g (2*n)
    rw [← pow_mul]
    refine h.trans_eq ?_
    rw [← pow_mul,mul_left_comm])
  have c := schwarz (W := ⊤) (symm x ((A^2) x)) (fun x _ => pos x) trivial trivial
  have e : B (A x) (A x) = -B x ((A^2) x) := by
    rw [hA,pow_two,Module.End.mul_apply]
  rw [e]
  refine (neg_le_abs _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg a) (pos x)))
  nlinarith only [c,mul_le_mul_of_nonneg_left r (pos x)]

/-- **A symmetric operator with a small antisymmetric part.** The bounds of S and A may be taken
from their growth. -/
theorem weighted (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (hS : ∀ x y, B (S x) y = B x (S y)) (hA : ∀ x y, B (A x) y = -B x (A y)) (s1 : 1 ≤ s)
    (a0 : 0 ≤ a) (gS : ∀ x, ∃ L, ∀ n : ℕ, B ((S^n) x) ((S^n) x) ≤ L * s^(2*n))
    (gA : ∀ x, ∃ L, ∀ n : ℕ, B ((A^n) x) ((A^n) x) ≤ L * a^(2*n)) (x y : V) (T : ℕ) :
    |B x (((S+A)^T) y)| ≤ (s+a) * (s^2 + 5*a^2)^(T/2) * (√(B x x) * √(B y y)) := by
  let C : PreInnerProductSpace.Core ℝ V := {
    inner := fun x y => B x y
    conj_inner_symm := fun x y => symm y x
    re_inner_nonneg := pos
    add_left := fun x y z => by rw [map_add,LinearMap.add_apply]
    smul_left := fun x y r => by rw [map_smul]; rfl }
  let _ : PreInnerProductSpace.Core ℝ V := C
  let _ : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore C
  have n (x : V) : ‖x‖ = √(B x x) := norm_eq_sqrt_real_inner x
  have n2 (x : V) : ‖x‖^2 = B x x := (real_inner_self_eq_norm_sq x).symm
  have fS : Frame B ⊤ S := ⟨symm,fun x _ => pos x,fun _ _ => trivial,hS⟩
  have bS (x : V) : ‖S x‖ ≤ s * ‖x‖ := by
    obtain ⟨L,hL⟩ := gS x
    refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans s1) (norm_nonneg x))
    rw [mul_pow,n2,n2]
    exact fS.rate trivial (Eventually.of_forall hL)
  have bA (x : V) : ‖A x‖ ≤ a * ‖x‖ := by
    obtain ⟨L,hL⟩ := gA x
    refine le_of_sq_le_sq ?_ (mul_nonneg a0 (norm_nonneg x))
    rw [mul_pow,n2,n2]
    exact skew_rate symm pos hA hL
  have m := many_steps (S := S) (A := A) hS hA s1 a0 bS bA y T
  have c : |B x (((S+A)^T) y)| ≤ ‖x‖ * ‖((S+A)^T) y‖ := abs_real_inner_le_norm x _
  refine c.trans ((mul_le_mul_of_nonneg_left m (norm_nonneg x)).trans_eq ?_)
  rw [n x,n y]
  ring

end

end
end Theory.WilsonWeighted
