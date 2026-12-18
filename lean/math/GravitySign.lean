import math.PremiseLinks
import math.Reciprocity
import math.SpectralBounds

/-!
# Sign of the static response from a lower bound on a shear mode

Use the convention in which the kinetic quadratic form is minus half
the time symbol of the field equation, contracted with the velocity.
This identifies the energy to which the energy bound applies. A lower bound on
unrelated particle energies alone would say nothing about this sign.
-/
namespace Theory.GravitySign
open Matrix Forces PremiseLinks Reciprocity
noncomputable section

/-- The two equal entries of a symmetric spatial shear supply the factor two. -/
def shear (v : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then v else 0

def kinetic (a b c d e v : ℝ) : ℝ :=
  let K := candidate a b c d e ![1,0,0,0] (shear v)
  show ℝ from -(v * K 1 2 + v * K 2 1) / 2

theorem shear_energy (a b c d e v : ℝ) : kinetic a b c d e v = a * v ^ 2 := by
  simp [kinetic, candidate, shear, ksq_eq, eta_12, eta_21]
  ring
end
end Theory.GravitySign

namespace Theory.GravitySign
open Matrix Forces PremiseLinks Reciprocity
noncomputable section

/-- A nonnegative coefficient gives a floor. For a negative coefficient
the shear velocity can be chosen to go below any proposed floor. -/
theorem bounded_iff (a b c d e : ℝ) :
    (∃ E, EnergyFloor (Set.range (kinetic a b c d e)) E) ↔ 0 ≤ a := by
  constructor
  · rintro ⟨E, floor⟩
    have h v := floor _ ⟨v,rfl⟩
    simp only [shear_energy] at h
    have hE : E ≤ 0 := by simpa using h 0
    by_contra! ha
    have hp := h (Real.sqrt ((E - 1) / a))
    rw [Real.sq_sqrt (div_nonneg_of_nonpos (by linarith) ha.le),
      mul_div_cancel₀ _ ha.ne] at hp
    linarith
  · intro ha
    refine ⟨0, ?_⟩
    rintro _ ⟨v,rfl⟩
    rw [shear_energy]
    positivity

/-- A nonzero static source excludes the zero equation. For positive
masses the contraction is positive, hence its negative, the static
potential in this convention, is strictly negative. -/
theorem static_response (a b c d e : ℝ)
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hrec : Reciprocal a b c d e)
    (E : ℝ) (floor : EnergyFloor (Set.range (kinetic a b c d e)) E)
    (m₁ m₂ : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (ht : k 0 = 0) (hk : 0 < ksq k)
    (field : ∀ μ ν, candidate a b c d e k h μ ν = staticStress m₁ μ ν) :
    0 < a ∧ -(∑ μ, ∑ ν, sgn μ * sgn ν * staticStress m₂ μ ν * h μ ν) < 0 := by
  have ha := (bounded_iff a b c d e).mp ⟨E,floor⟩
  have hw := Links.newton_weight_from_weak_field_equation a b c d e hcons
    (gauge_of_reciprocal hcons hrec) m₁ m₂ k h ht field
  rw [static_spin_two] at hw
  have hp := (div_pos (mul_pos h₁ h₂) two_pos).trans_eq hw.symm
  have ha' : 0 < a := ha.lt_of_ne fun he => by
    rw [← he, zero_mul, zero_mul] at hp
    exact lt_irrefl _ hp
  exact ⟨ha', neg_neg_of_pos (pos_of_mul_pos_right hp (mul_pos ha' hk).le)⟩
end
end Theory.GravitySign
