import math.SqueezeEquation
import math.Stone
import math.QuantumField

/-!
# The free Hamiltonian on the squeezed series

The kth coefficient is a vector of energy 2k. The free flow therefore
rotates the series argument by exp(−2it). Differentiability of this
rotation puts each of the vectors in the full Hamiltonian domain.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open DiskVectors QuantumField Stone Complex
open scoped ComplexConjugate

def rotation (t : ℝ) := phase (-t) ^ 2

theorem rotation_zero : rotation 0 = 1 := by simp [rotation, phase]

theorem rotation_norm (t : ℝ) : ‖rotation t‖ = 1 := by rw [rotation, norm_pow, norm_phase, one_pow]

theorem rotation_unit (t : ℝ) : rotation t * conj (rotation t) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, rotation_norm]
  norm_num

theorem rotation_rate (t : ℝ) : HasDerivAt rotation (-I * 2 * rotation t) t := by
  apply ((phase_derivative (hasDerivAt_id' t).neg).pow 2).congr_deriv
  simp [rotation]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Flow H} {e : ℕ → H} {z : ℂ}

def Spacing (F : Flow H) (e : ℕ → H) :=
  ∀ t (k : ℕ), F.U t (e k) = (rotation t)^k • e k

theorem Spacing.rotate (h : Spacing F e) (he : Ratio e) (hz : ‖z‖ < 1) (t : ℝ) :
    F.U t (vec e z) = vec e (rotation t * z) := by
  have a := ((he.series hz).mapL (F.U t).toLinearIsometry.toContinuousLinearMap)
  change HasSum (fun k => F.U t (z^k • e k)) (F.U t (vec e z)) at a
  apply a.unique
  exact (he.series (show ‖rotation t * z‖ < 1 by simpa [rotation_norm] using hz)).congr_fun
    fun k => by rw [map_smul, h t k, mul_pow, smul_smul, mul_comm]

theorem Spacing.energy (h : Spacing F e) (he : Ratio e) (hz : ‖z‖ < 1) :
    (vec e z, (2*z) • vec (nextCoeff e) z) ∈ (generator F).graph := by
  have d : HasDerivAt (fun t => F.U t (vec e z)) (-I • (2*z) • vec (nextCoeff e) z) 0 := by
    simp_rw [h.rotate he hz]
    have r := (rotation_rate 0).mul_const z
    rw [rotation_zero, mul_one] at r
    apply ((he.deriv hz).scomp_of_eq 0 r (by rw [rotation_zero, one_mul])).congr_deriv
    module
  let x : (generator F).domain := ⟨vec e z, d.differentiableAt⟩
  exact (generator F).mem_graph_iff.mpr ⟨x, rfl,
    smul_right_injective H (neg_ne_zero.mpr I_ne_zero) ((at_zero F x).unique d)⟩

/-- J and its complex conjugate multiply the two adjoint fields in
the Hamiltonian. This is the raising coefficient after free rotation. -/
def interaction (J : ℝ → ℂ) (t : ℝ) := conj (rotation t) * (-I * J t)

variable {J : ℝ → ℂ}

theorem interaction_cont (hJ : Continuous J) : Continuous (interaction J) :=
  (continuous_iff_continuousAt.mpr fun t => (rotation_rate t).continuousAt).star.mul
    (continuous_const.mul hJ)

def coord (J : ℝ → ℂ) (a t : ℝ) := rotation t * disk (interaction J) a t

theorem coord_lt (hJ : Continuous J) (a t : ℝ) : ‖coord J a t‖ < 1 := by
  rw [coord, norm_mul, rotation_norm, one_mul]
  exact disk_lt a (interaction_cont hJ) t

theorem coord_rate (hJ : Continuous J) (a t : ℝ) :
    HasDerivAt (coord J a) (-I * (2 * coord J a t + 2 * J t +
      2 * conj (J t) * coord J a t ^ 2)) t := by
  apply ((rotation_rate t).mul (disk_rate a (interaction_cont hJ) t)).congr_deriv
  simp only [coord, interaction, map_mul, map_neg, conj_I, neg_neg, starRingEnd_self_apply]
  linear_combination -2 * I * J t * rotation_unit t

theorem prefactor_rate (hJ : Continuous J) (d : ℕ) (a t : ℝ) :
    HasDerivAt (factor d (interaction J) a)
      (-I * conj (J t) * (d:ℂ) * coord J a t * factor d (interaction J) a t) t := by
  apply (factor_rate a (interaction_cont hJ) d t).congr_deriv
  simp only [coord, interaction, map_mul, map_neg, conj_I, neg_neg, starRingEnd_self_apply]
  ring

end
end Theory.Squeezing
