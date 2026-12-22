import math.ChargeStrip

/-!
# Removing low energies from the real-edge bound of the strip
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open BoostAxis
open scoped ComplexConjugate
variable {r t : ℝ} {z : ℂ} {p : V} {ν : Measure V} [IsFiniteMeasure ν]

variable {a b m : ℝ}

def slice (a : ℝ) := {p : V | p 3 ∈ Ioo 0 a}

theorem slice_open (a : ℝ) : IsOpen (slice a) :=
  isOpen_Ioo.preimage (show Continuous (fun p : V => p 3) by fun_prop)

theorem detects (u : p ∈ slice a) : 0 < multiplier (π/a) p := by
  have j : 0 < p 3 := u.1
  have y : 0 < a := j.trans u.2
  have l : π/a*p 3 ≤ π := by
    rw [div_mul_eq_mul_div,div_le_iff₀ y]
    exact mul_le_mul_of_nonneg_left u.2.le pi_pos.le
  have v := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) l (by positivity)
  rw [cos_zero] at v
  exact sub_pos.mpr v

theorem weighted_integrable (t : ℝ) : Integrable (multiplier t) ν := by
  refine Integrable.of_bound (by unfold multiplier; fun_prop) 2 (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (multiplier_range t p).1]
  exact (multiplier_range t p).2

def Edge (ν : Measure V) (m : ℝ) :=
  ∀ b : ℝ, 0 < b → b < m → ∀ K t : ℝ, ∀ᶠ r : ℝ in atTop,
    ∀ s ∈ Icc (-K) K, ‖response ν r t s‖ ≤ exp (-b*r)

end
end Theory.ChargeDecay
