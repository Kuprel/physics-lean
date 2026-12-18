import math.ConeDensity
import math.ConeSpectrum
import math.PhotonAxis

/-!
# Two massless momenta fill the future cone

Split along the spatial direction. Both energies are nonnegative
and at most the total energy, including for a null total momentum.
-/
namespace Theory.MaxwellReadings.PhotonCone
noncomputable section
open SpinFrame Matrix ScalarField Wigner

theorem decompose {p : Four} (h : p ∈ FutureSpectrum.cone) :
    ∃ a ∈ nullFront, ∃ b ∈ nullFront, a + b = p := by
  obtain ⟨R,t,e⟩ := LightKernel.align p
  have hr : ScalarField.radius p ≤ p 0 := by
    have hv := h.2
    have hz := h.1
    have sq : ScalarField.radius p ^ 2 = (p 1)^2 + (p 2)^2 + (p 3)^2 :=
      Real.sq_sqrt (by positivity)
    simp only [Wigner.interval] at hv
    nlinarith
  let A : Four := ![(p 0 + ScalarField.radius p)/2,0,0,(p 0 + ScalarField.radius p)/2]
  let B : Four := ![(p 0 - ScalarField.radius p)/2,0,0,-((p 0 - ScalarField.radius p)/2)]
  have a : 0 ≤ (p 0 + ScalarField.radius p)/2 := div_nonneg (add_nonneg h.1 (Real.sqrt_nonneg _)) (by norm_num)
  have b : 0 ≤ (p 0 - ScalarField.radius p)/2 := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
  have ab : A + B = LightKernel.axis p := by
    ext i
    fin_cases i <;> simp [A,B,LightKernel.axis] <;> ring
  refine ⟨toMatrix R *ᵥ A,⟨by rw [t]; exact a,?_⟩,toMatrix R *ᵥ B,⟨by rw [t]; exact b,?_⟩,?_⟩
  · rw [(isFrame_toMatrix R).interval_mulVec]
    simp [A,Wigner.interval]
  · rw [(isFrame_toMatrix R).interval_mulVec]
    simp [B,Wigner.interval]
  · rw [← mulVec_add,ab,e]

theorem norm_eq {q : Four} (h : q ∈ nullFront) : ‖q‖ = q 0 := by
  have a := h.1
  have b := h.2
  simp only [Wigner.interval] at b
  refine le_antisymm ((pi_norm_le_iff_of_nonneg a).mpr ?_)
    ((le_abs_self _).trans (norm_le_pi_norm q 0))
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact le_of_eq (abs_of_nonneg a)
  all_goals apply (sq_le_sq₀ (abs_nonneg _) a).mp
  all_goals rw [sq_abs]
  · change (q 1)^2 ≤ _
    nlinarith [sq_nonneg (q 2),sq_nonneg (q 3)]
  · change (q 2)^2 ≤ _
    nlinarith [sq_nonneg (q 1),sq_nonneg (q 3)]
  · change (q 3)^2 ≤ _
    nlinarith [sq_nonneg (q 1),sq_nonneg (q 2)]

end
end Theory.MaxwellReadings.PhotonCone
