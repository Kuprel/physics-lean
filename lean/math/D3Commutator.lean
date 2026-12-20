import math.D3Adjoint

/-!
# The collective oscillator

The moves by one have commutator N. Every finite brane table is
annihilated by sufficiently many falls. These are the two algebraic
inputs for an explicit orthogonal projection.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset MvPolynomial
variable {N : ℕ}

theorem derivative_unit (p : MatrixOscillator.Poly (Fin N)) :
    down N 1 (power N 1 * p) = power N 1 * down N 1 p + (N:ℂ) • p := by
  rw [mul_comm (power N 1),mul_comm (power N 1),power]
  simp only [pow_one,Finset.mul_sum,map_sum,derivative_mul,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem commutator (x : Table N) :
    fall N 1 (rise N 1 x) = rise N 1 (fall N 1 x) + (N:ℂ) • x := by
  apply faithful
  rw [fall_formula,rise_formula,derivative_unit,map_add,rise_formula,fall_formula,map_smul]

theorem through (x : Table N) (d : ℕ) :
    fall N 1 ((rise N 1 ^ (d+1)) x) =
      (rise N 1 ^ (d+1)) (fall N 1 x) + (((d+1:ℕ):ℂ) * N) • ((rise N 1 ^ d) x) := by
  induction d with
  | zero => simp [commutator]
  | succ d ih =>
    rw [pow_succ' _ (d+1),Module.End.mul_apply,commutator,ih,map_add,map_smul,
      Module.End.mul_apply,add_assoc,← Module.End.mul_apply,← pow_succ',
      show rise N 1 ((rise N 1 ^ d) x) = (rise N 1 ^ (d+1)) x by
        rw [pow_succ',Module.End.mul_apply],← add_smul,Nat.cast_succ (d+1),add_mul,one_mul]

theorem vanish_poly (p : MatrixOscillator.Poly (Fin N)) :
    ∃ k : ℕ, ∀ d ≥ k, (down N 1 ^ d) p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,fun d h => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm,pow_succ,Module.End.mul_apply,derivative_sum]
    simp
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,fun d h => ?_⟩
    rw [map_add,ha d ((le_max_left _ _).trans h),hb d ((le_max_right _ _).trans h),add_zero]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    have r (d : ℕ) : (down N 1 ^ (d+1)) (p * X i) =
        ((down N 1 ^ (d+1)) p) * X i + ((d+1:ℕ):ℂ) • ((down N 1 ^ d) p) := by
      induction d with
      | zero => simp [derivative_mul]
      | succ d ih =>
        rw [pow_succ' _ (d+1),Module.End.mul_apply,ih,map_add,derivative_mul,map_smul,
          Module.End.mul_apply,add_assoc,← Module.End.mul_apply,← pow_succ',← one_smul ℂ
            ((down N 1 ^ (d+1)) p),smul_smul,mul_one,← Module.End.mul_apply,← pow_succ',
          ← add_smul,Nat.cast_succ (d+1),add_comm (1:ℂ)]
    refine ⟨a+1,fun d h => ?_⟩
    cases d with
    | zero => omega
    | succ d => rw [r,ha _ (by omega),ha _ (by omega),zero_mul,smul_zero,add_zero]

theorem locally_nilpotent (x : Table N) : ∃ k : ℕ, (fall N 1 ^ (k+1)) x = 0 := by
  obtain ⟨k,h⟩ := vanish_poly (expand N x)
  have d (u : ℕ) : expand N ((fall N 1 ^ u) x) = (down N 1 ^ u) (expand N x) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ',Module.End.mul_apply,fall_formula,ih,pow_succ',Module.End.mul_apply]
  exact ⟨k,faithful (by rw [d,h _ (by omega),map_zero])⟩

end
end Theory.Giant.Sea
