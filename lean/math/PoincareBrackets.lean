import math.PoincarePaths

/-!
# Rotations, boosts and translations

Differentiate the Pauli action and compute the real brackets in the
project's ten-generator convention, including the signs in the boost
commutators. The spinor and translation components are checked separately.
-/
namespace Theory.PoincareDomain
open SpinFrame Matrix PoincareCocycle Gen
open scoped Matrix.Norms.Operator
noncomputable section

def lorentz : Gen → Four → Four
  | Rx, p => ![0,0,-p 3,p 2]
  | Ry, p => ![0,p 3,0,-p 1]
  | Rz, p => ![0,-p 2,p 1,0]
  | Bx, p => ![-p 1,-p 0,0,0]
  | By, p => ![-p 2,0,-p 0,0]
  | Bz, p => ![-p 3,0,0,-p 0]
  | _, _ => 0

set_option maxHeartbeats 1200000 in
theorem differentiated (i : Gen) (p : Four) : spinAction (axis i).2 p = lorentz i p := by
  have h₂ : starRingEnd ℂ (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]
  cases i <;> simp [axis,basis,rotationBoost,shift,lorentz,spinAction]
  all_goals
    ext j
    fin_cases j <;>
      norm_num [pack,unpack,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        Matrix.conjTranspose_apply,h₂,
        Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

set_option maxHeartbeats 1600000 in
theorem spin_part (i j : Gen) :
    (axis i).2 * (axis j).2 - (axis j).2 * (axis i).2 = (bracket axis i j).2 := by
  cases i <;> cases j <;> simp only [axis,basis,rotationBoost,shift,bracket,Prod.snd_neg,
    Prod.snd_zero,zero_mul,mul_zero,neg_zero,sub_self]
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
      norm_num
  all_goals
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im]

set_option maxHeartbeats 1000000 in
theorem vector_part (i j : Gen) :
    spinAction (axis i).2 (axis j).1 - spinAction (axis j).2 (axis i).1 =
      (bracket axis i j).1 := by
  rw [differentiated,differentiated]
  cases i <;> cases j <;> simp [axis,basis,rotationBoost,shift,bracket,lorentz]

theorem tangents (i j : Gen) :
    cross (axis i) (axis j) - cross (axis j) (axis i) = bracket axis i j :=
  Prod.ext (vector_part i j) (spin_part i j)

theorem map_bracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Ambient →L[ℝ] E) (i j : Gen) :
    F (bracket axis i j) = bracket (fun k => F (axis k)) i j := by
  cases i <;> cases j <;> simp [bracket]

end
end Theory.PoincareDomain
