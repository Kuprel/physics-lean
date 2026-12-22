import math.NullSymplectic
import physics.NullCurrentTransform

/-!
# Canonical null symplectic form on a generator

Pair the derivative of the first field with the second field after
a finite modular dilation. The same-frequency products vanish. The
mixed product recovers the one-particle matrix element, including the
factor iℏ/2. The computation is performed before differentiating in
modular time.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Mode

variable (v w : Mode)

theorem potential_cont (ℏ : ℝ) : Continuous (v.potential ℏ) :=
  (show Differentiable ℝ (v.potential ℏ) from fun t =>
    (v.potential_deriv ℏ t).differentiableAt).continuous

theorem pairing_integrable (ℏ b s : ℝ) {h : ℝ → ℂ} (hh : Integrable h) :
    Integrable (fun u => h u * w.potential ℏ (zoom b u s)) := by
  have c : Continuous (fun u => w.potential ℏ (zoom b u s)) :=
    (w.potential_cont ℏ).comp (by unfold zoom;fun_prop)
  refine (hh.norm.mul_const (‖I * κ ℏ‖ * ∫ r, ‖w.amplitude r‖)).mono'
    (hh.aestronglyMeasurable.mul c.aestronglyMeasurable) ?_
  exact ae_of_all _ fun u => by
    simp only [norm_mul (h u)]
    exact mul_le_mul_of_nonneg_left (w.potential_bound ℏ _) (norm_nonneg _)

theorem same_sign (ℏ b s : ℝ) :
    (∫ u, v.current ℏ u * w.potential ℏ (zoom b u s)) = 0 := by
  rw [w.pairing ℏ b s (v.current_integrable ℏ)]
  simp_rw [v.current_negative ℏ (mul_pos (Real.exp_pos _) (momentum_pos _)).le,mul_zero]
  simp

theorem opposite_sign {ℏ : ℝ} (h : 0 < ℏ) (b s : ℝ) :
    (∫ u, conj (v.current ℏ u) * w.potential ℏ (zoom b u s)) =
      I * ℏ / 2 * v.matrix w b s := by
  have k : (π:ℂ) * (κ ℏ:ℂ)^2 = ℏ / 2 := by
    have a : π * (κ ℏ)^2 = ℏ / 2 := by
      rw [κ,Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero]
    exact_mod_cast a
  rw [w.pairing ℏ b s (conjugate_int (v.current_integrable ℏ)),matrix,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [v.creation_inverse,show v.amplitude (π*s+r) = v.value (momentum (π*s+r)) from rfl,
    momentum_shift]
  linear_combination (I * conj (v.value (Real.exp (2*π*s)*momentum r)) *
    LightFront.unit (phase b s r) * w.amplitude r) * k

end Mode

end
end Theory.NullStress
