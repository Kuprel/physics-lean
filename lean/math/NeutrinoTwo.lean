import math.NeutrinoPhase

/-!
# Two-flavour vacuum oscillations

Take the electron flavour first. A real rotation gives the usual
two-state formula. Independent rephasings of flavour and mass
states leave the probability unchanged.
-/
namespace Theory.Neutrino
open Matrix YukawaSpectrum MassRephasing
open Real (sin cos)
open scoped ComplexConjugate
noncomputable section

def rotation (θ : ℝ) : Mat 2 := !![cos θ,sin θ;-sin θ,cos θ]

theorem orthogonal (θ : ℝ) : (rotation θ)ᴴ * rotation θ = 1 := by
  have e : (cos θ:ℂ)^2 + (sin θ:ℂ)^2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  unfold rotation
  generalize cos θ = x at *
  generalize sin θ = y at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination e

theorem rephased {n : ℕ} {U : Mat n} (hu : Uᴴ*U = 1) (m : Fin n → ℝ) (E L : ℝ)
    (α β : Fin n) {p q : Fin n → ℂ} (hp : Phases p) (hq : Phases q) :
    prob (vacuum (change U p q) m E) L α β = prob (vacuum U m E) L α β := by
  have e : flow (vacuum (change U p q) m E) L β α =
      (p β * conj (p α)) * flow (vacuum U m E) L β α := by
    rw [vacuum,vacuum,amplitude (preserves hu hp hq),amplitude hu,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [entry,map_mul]
    have h : q i * conj (q i) = 1 := cancel (hq i)
    linear_combination (p β * conj (p α) * U β i * conj (U α i) *
      phase (m i ^ 2 / (2*E) * L)) * h
  rw [prob,prob,e,norm_mul,norm_mul,RCLike.norm_conj,hp,hp,one_mul,one_mul]

def split (m : Fin 2 → ℝ) := m 1 ^ 2 - m 0 ^ 2

theorem transition (θ : ℝ) (f : Fin 2 → ℝ) (L : ℝ) :
    flow (hamiltonian (rotation θ) f) L 1 0 =
      ((sin θ * cos θ : ℝ):ℂ) * (phase (f 1 * L) - phase (f 0 * L)) := by
  rw [amplitude (orthogonal θ),Fin.sum_univ_two]
  simp only [rotation,of_apply,cons_val_zero,cons_val_one,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem conversion (θ : ℝ) (m : Fin 2 → ℝ) (E L : ℝ) :
    prob (vacuum (rotation θ) m E) L 0 1 =
      sin (2*θ)^2 * sin (split m * L / (4*E))^2 := by
  rw [prob,vacuum,transition,norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_difference,
    mul_pow,sq_abs,mul_pow 2,sq_abs,Real.sin_two_mul]
  rw [show (m 1^2/(2*E)*L - m 0^2/(2*E)*L)/2 = split m * L / (4*E) by
    unfold split; ring]
  ring

end
end Theory.Neutrino
