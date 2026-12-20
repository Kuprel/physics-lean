import math.D3OneHole

/-!
# One extra radial power in the complex moment

The mixed moment with one extra z and one extra conjugate z gives
the operator ∑ ∂ᵢʳ Xᵢ. Its order matters. On a determinant the
ordinary descent by q acquires the factor 'original level plus one'.
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater MvPolynomial Finset
open CompletedFock
open scoped InnerProductSpace

variable {N : ℕ}

def jet (N r : ℕ) : Module.End ℂ (MatrixOscillator.Poly (Fin N)) :=
  ∑ i : Fin N, (jets i r).comp (LinearMap.mul ℂ _ (X i))

theorem jet_apply (r : ℕ) (p : MatrixOscillator.Poly (Fin N)) :
    jet N r p = ∑ i, jets i r (X i * p) := by
  simp [jet,LinearMap.sum_apply]

theorem base (p : MatrixOscillator.Poly (Fin N)) : jet N 0 p = power N 1 * p := by
  simp [jet_apply,jets,power,sum_mul]

theorem weighted_product (s : Levels N) (σ : Equiv.Perm (Fin N)) (q : ℕ) :
    jet N (q+1) (Slater.product s σ) =
      ∑ j, (((s j:ℂ)+1) * (s j).descFactorial q) •
        Slater.product (Slater.lower s j q) σ := by
  rw [jet_apply,← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro j _
  rw [Slater.factor s σ j,← mul_assoc,← pow_succ',
    jets_power _ _ _ (constant_rest s σ j _ (notMem_erase _ _)),
    Slater.lower,change_one,Nat.succ_sub_succ_eq_sub,Nat.succ_descFactorial_succ]
  simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_one,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem weighted_det (s : Levels N) (q : ℕ) :
    jet N (q+1) (Slater.det s) =
      ∑ j, (((s j:ℂ)+1) * (s j).descFactorial q) • Slater.det (Slater.lower s j q) := by
  simp only [expansion,map_sum,Units.smul_def,map_zsmul,weighted_product,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem shifted (i : Fin N) (r : ℕ) (p : MatrixOscillator.Poly (Fin N)) :
    jets i (r+1) (power N 1 * p) = power N 1 * jets i (r+1) p +
      ((r:ℂ)+1) • jets i r p := by
  have a : pderiv i (power N 1) = 1 := by
    simp [power,pderiv_X]
  induction r with
  | zero => simp [jets_step,a,show jets i 0 = 1 by simp [jets],add_comm]
  | succ r ih =>
    rw [jets_step,ih,map_add,pderiv_mul,a,one_mul,Derivation.map_smul,← jets_step,← jets_step]
    push_cast
    rw [add_smul ((r:ℂ)+1),one_smul]
    abel

theorem through_trace (r : ℕ) (p : MatrixOscillator.Poly (Fin N)) :
    jet N (r+1) (power N 1 * p) =
      power N 1 * jet N (r+1) p + ((r:ℂ)+1) • jet N r p := by
  simp only [jet_apply,mul_left_comm (X _) (power N 1),shifted,sum_add_distrib,
    mul_sum,Finset.smul_sum]

end
end Theory.Giant.Sea.Height
