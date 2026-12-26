import Mathlib
import math.Irreducible

/-!
# An approximate quantum Singleton bound for two erasure patterns

The two receivers have registers BC and AC and can append arbitrary
finite workspaces. The register D is unavailable to both. It can include
a purifying register of the encoder. For a fixed basis value of C the
overlap of their two pulled-back targets is bounded by one. Summing
over C gives a dimension bound, independent of the other registers.
-/

namespace Theory.Erasure
noncomputable section
open Matrix Complex
variable {K A B C D I J W : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype I] [Fintype J] [Fintype W]

private theorem energy_dot (v : W → ℂ) :
    ∑ i, normSq (v i) = (star v ⬝ᵥ v).re := by
  simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]

theorem preserves [DecidableEq W] {U : Matrix A W ℂ} (hu : Uᴴ * U = 1)
    (v : W → ℂ) : ∑ i, normSq (∑ j, U i j * v j) = ∑ j, normSq (v j) := by
  change ∑ i, normSq ((U *ᵥ v) i) = _
  rw [energy_dot,energy_dot,Matrix.star_mulVec,← dotProduct_mulVec,Matrix.mulVec_mulVec,
    hu,one_mulVec]

/-- A candidate preimage of the target maximally entangled state times
an ancillary vector. a is lost, b is received and k is the reference. -/
def target (U : Matrix (K × I) B ℂ) (β : A → I → ℂ) (a : A) (b : B) (k : K) :=
  ∑ i, star (U (k,i) b) * β a i

theorem scalar_estimate (z u v : ℂ) :
    normSq z ≤ 2 * (star u * v).re + 3 * (normSq (z-u) + normSq (z-v)) := by
  simp only [normSq_apply,sub_re,sub_im,Complex.star_def,mul_re,conj_re,conj_im]
  nlinarith only [sq_nonneg (u.re + v.re - z.re),sq_nonneg (u.im + v.im - z.im),
    sq_nonneg (z.re-u.re),sq_nonneg (z.im-u.im),sq_nonneg (z.re-v.re),sq_nonneg (z.im-v.im)]

theorem scalar_upper (u v : ℂ) :
    2 * (u * star v).re ≤ normSq u + normSq v := by
  rw [Complex.star_def]
  linarith [normSq_sub u v,normSq_nonneg (u-v)]

omit [Fintype K] in
/-- Exchange the two lost indices before applying the norm bound. -/
theorem regroup (U : Matrix (K × I) B ℂ) (V : Matrix (K × J) A ℂ)
    (β : A → I → ℂ) (γ : B → J → ℂ) (k : K) :
    ∑ a, ∑ b, star (target U β a b k) * target V γ b a k =
      ∑ i, ∑ j, (∑ b, U (k,i) b * γ b j) * star (∑ a, V (k,j) a * β a i) := by
  simp only [target,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    enter [2,a,2,b]
    rw [Finset.sum_comm]
  conv_rhs =>
    enter [2,i,2,j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem column_sum [DecidableEq B] (U : Matrix (K × I) B ℂ) (h : Uᴴ * U = 1)
    (γ : B → J → ℂ) :
    (∑ k, ∑ i, ∑ j, normSq (∑ b, U (k,i) b * γ b j)) = ∑ b, ∑ j, normSq (γ b j) := by
  rw [← Fintype.sum_prod_type',Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => preserves h (fun b => γ b j)

theorem crossed [DecidableEq A] [DecidableEq B]
    (U : Matrix (K × I) B ℂ) (V : Matrix (K × J) A ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (β : A → I → ℂ) (γ : B → J → ℂ) :
    (∑ k, ∑ a, ∑ b, 2 * (star (target U β a b k) * target V γ b a k).re) ≤
      (∑ b, ∑ j, normSq (γ b j)) + (∑ a, ∑ i, normSq (β a i)) := by
  rw [← column_sum U hu γ,← column_sum V hv β,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← Complex.re_sum,regroup]
  simp only [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => scalar_upper _ _

omit [Fintype B] [Fintype C] in
private theorem fiber [DecidableEq B] [DecidableEq C]
    (U : Matrix (K × I) (B × C) ℂ) (hu : Uᴴ * U = 1) (c : C) :
    let M := U.submatrix id (fun b => (b,c))
    Mᴴ * M = 1 := by
  intro M
  ext b b'
  have h := congrArg (fun X : Matrix (B × C) (B × C) ℂ => X (b,c) (b',c)) hu
  simpa [M,Matrix.mul_apply,Matrix.one_apply] using h

/-- The decoder sees BC. The pure ancillary vector may depend on the
lost wires, and also on a register D that neither party receives. -/
structure View (K D A B C I : Type)
    [Fintype K] [Fintype D] [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    [DecidableEq B] [DecidableEq C] where
  U : Matrix (K × I) (B × C) ℂ
  u : Uᴴ * U = 1
  β : D → A → I → ℂ
  bound : (∑ d, ∑ a, ∑ i, normSq (β d a i)) ≤ 1

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

def View.wave (v : View K D A B C I) (d : D) (c : C) (k : K) (a : A) (b : B) :=
  target v.U (v.β d) a (b,c) k

theorem overlap (v : View K D A B C I) (w : View K D B A C J) :
    (∑ c, ∑ d, ∑ k, ∑ a, ∑ b, 2 * (star (v.wave d c k a b) * w.wave d c k b a).re) ≤
      2 * Fintype.card C := by
  calc
    _ ≤ ∑ _c : C, (2:ℝ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      apply le_trans _ (show (∑ d, ∑ b, ∑ j, normSq (w.β d b j)) +
          (∑ d, ∑ a, ∑ i, normSq (v.β d a i)) ≤ 2 by linarith [w.bound,v.bound])
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun d _ =>
        crossed _ _ (fiber v.U v.u c) (fiber w.U w.u c) (v.β d) (w.β d)
    _ = _ := by simp [mul_comm]

def mass (X : W → K → ℂ) : ℝ := ∑ x, ∑ k, normSq (X x k)
def gap (X Y : W → K → ℂ) : ℝ := ∑ x, ∑ k, normSq (X x k - Y x k)

theorem estimate (X Y Z : W → K → ℂ) :
    mass X ≤ (∑ x, ∑ k, 2 * (star (Y x k) * Z x k).re) +
      3 * (gap X Y + gap X Z) := by
  simp only [gap,mass,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => scalar_estimate _ _ _

/-- A two-pattern Singleton inequality with a quantitative error term.
The bijection e orders the encoded coordinates by common, inaccessible,
second-only and first-only wires. -/
theorem singleton (e : (C × D × A × B) ≃ W)
    (v : View K D A B C I) (w : View K D B A C J)
    (X Y Z : W → K → ℂ)
    (hy : ∀ c d a b k, Y (e (c,d,a,b)) k = v.wave d c k a b)
    (hz : ∀ c d a b k, Z (e (c,d,a,b)) k = w.wave d c k b a) :
    mass X ≤ 2 * Fintype.card C + 3 * (gap X Y + gap X Z) := by
  apply (estimate X Y Z).trans
  apply add_le_add_left
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,hy,hz]
  refine le_trans ?_ (overlap v w)
  apply le_of_eq
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem logarithmic {s t r : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (h : s ≤ 2*t + 3*(s*r)) :
    Real.log s * (1-6*r) ≤ Real.log 4 + Real.log t := by
  have hs' := Real.log_nonneg hs
  rw [← Real.log_mul (by norm_num) (by linarith)]
  by_cases h₀ : 1 - 6*r ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hs' h₀).trans (Real.log_nonneg (by linarith))
  · refine le_trans (mul_le_of_le_one_right hs' (by linarith)) (Real.log_le_log (by linarith) ?_)
    nlinarith

end
end Theory.Erasure
