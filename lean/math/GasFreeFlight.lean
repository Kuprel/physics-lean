import math.GasFlux

/-!
# Zero production need not control a null derivative

A collisionless gas at rest may have a spatially varying occupation.
Its current has no spatial components and is independent of time.
An observer following the null generator still samples the gradient.
At the origin the occupation stays fixed at exp(-1), while the ratio
of the null entropy derivative to the null energy can be any real number.
-/
namespace Theory.GasFreeFlight
noncomputable section
open Matrix Real MeasureTheory BoltzmannCollision BoltzmannCurrent GasFlux
  LightSheets Horizon PremiseLinks

def p : Unit → Four := fun _ => ![1,0,0,0]
def μ : Measure Unit := Measure.dirac ()
def gas (a : ℝ) (x : Four) (_ : Unit) := exp (a * x 1 - 1)
def along (a t : ℝ) := gas a (t • ray)

theorem massive : shell p 1 := by
  intro q
  norm_num [Wigner.interval, p, Forces.vec4_2, Forces.vec4_3]

theorem free (a : ℝ) (x : Four) : equation μ 0 p (gas a) x := by
  have hs (q : Unit) : streaming p (gas a) x q = 0 := by
    have ht : (fun t : ℝ => line (gas a) x 0 t q) = fun _ => gas a x q := by
      funext t
      simp [line, gas]
    simp [streaming, Fin.sum_univ_four, p, Forces.vec4_2, Forces.vec4_3, ht]
  intro φ _ _
  simp [hs, collision]

theorem reversible (a : ℝ) (x : Four) : divergence (current μ p (gas a)) x = 0 := by
  have hc (y : Four) (i : Fin 4) : current μ p (gas a) y i =
      p () i * BoltzmannCurrent.entropy (gas a y ()) := by
    simp [current, moment, μ]
  simp [divergence, Fin.sum_univ_four, hc, p, Forces.vec4_2, Forces.vec4_3,
    gas, Pi.single_apply]

theorem fixed_energy (a : ℝ) : quad (stress μ p (along a 0)) ray = exp (-1) := by
  simp [stress, μ, p, lower, along, gas, ray, quad_vec]

theorem arbitrary (a : ℝ) :
    HasDerivAt (flux μ p (along a)) (a * exp (-1)) 0 := by
  have he : flux μ p (along a) =
      fun t => BoltzmannCurrent.entropy (exp (a * t - 1)) := by
    funext t
    simp [flux, moment, μ, weight, p, along, gas, ray]
  rw [he]
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul a).sub_const 1).exp
  simpa [mul_comm] using chain hd (exp_pos _)

theorem violation (C : ℝ) :
    ∃ a, (∀ x, equation μ 0 p (gas a) x ∧ divergence (current μ p (gas a)) x = 0) ∧
      C * quad (stress μ p (along a 0)) ray < deriv (flux μ p (along a)) 0 := by
  refine ⟨C+1, fun x => ⟨free _ _, reversible _ _⟩, ?_⟩
  rw [fixed_energy, (arbitrary _).deriv]
  exact mul_lt_mul_of_pos_right (by linarith) (exp_pos _)
end
end Theory.GasFreeFlight

namespace Theory.GasFreeFlight
noncomputable section
open Matrix Real MeasureTheory BoltzmannCollision BoltzmannCurrent GasFlux
  LightSheets Horizon PremiseLinks

theorem floor : EnergyFloor (levels p) 0 := by
  rintro _ ⟨q,n,rfl⟩
  simp [p]
end
end Theory.GasFreeFlight
