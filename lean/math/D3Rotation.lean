import math.D3Symmetric
import math.QuantumField

/-!
# Time from the common rotation of the sphere coordinates

On the BPS sector time is the charge rotation. Compute its action on
the wave functions, including all superpositions at fixed brane count.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Pattern Equiv
open QuantumField (phase)

variable {N m : ℕ}

def degree (p : Profile N m) := ∑ j, p j * j.val

theorem degree_list (a : ListOf N m) : degree (profile a) = ∑ i, (a i).val := by
  conv_rhs =>
    rw [← Equiv.sum_comp (sigmaFiberEquiv a),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change Fintype.card {i // a i = j} * j.val = ∑ i : {i // a i = j}, (a i.val).val
  simp [fun i : {i // a i = j} => i.property]

theorem tensor_scale (a : ListOf N m) (z : ℂ) (x : Config m) :
    tensor a (z • x) = z^degree (profile a) * tensor a x := by
  rw [degree_list,tensor,tensor,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [monomial,monomial,Pi.smul_apply,smul_eq_mul,mul_pow]
  ring

theorem scaling (b : Profile N m → ℂ) (z : ℂ) (x : Config m) :
    symmetrize b (z • x) = symmetrize (fun p => z^degree p * b p) x := by
  rw [symmetrize,symmetrize,synthesis,synthesis]
  apply Finset.sum_congr rfl
  intro a _
  rw [tensor_scale,spread,spread]
  ring

theorem rotation (b : Profile N m → ℂ) (t : ℝ) (x : Config m) :
    symmetrize b (phase (-t) • x) =
      symmetrize (fun p => phase (t * -(degree p:ℝ)) * b p) x := by
  have e (k : ℕ) : phase (-t) ^ k = phase (t * -(k:ℝ)) := by
    rw [phase,phase,← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  simp_rw [scaling,e]

end
end Theory.Giant
