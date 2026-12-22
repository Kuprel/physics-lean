import math.NullCurrentTransform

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

theorem conjugate_int {X : Type*} [MeasureSpace X] {f : X → ℂ} (h : Integrable f) :
    Integrable (fun x => conj (f x)) :=
  h.norm.mono' (continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun _ => (norm_conj _).le)

namespace Mode

variable (v w : Mode)

def phase (b s r : ℝ) := momentum r * b * (Real.exp (2*π*s) - 1)

def matrix (b s : ℝ) :=
  ∫ r, conj (v.amplitude (π*s+r)) * LightFront.unit (phase b s r) * w.amplitude r

theorem potential_bound (ℏ : ℝ) (u : ℝ) :
    ‖v.potential ℏ u‖ ≤ ‖I * κ ℏ‖ * ∫ r, ‖v.amplitude r‖ := by
  rw [potential,norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le v.integrable.norm ?_)
    (norm_nonneg _)
  exact ae_of_all _ fun _ => by simp only [norm_mul,unit_norm,one_mul,le_refl]

theorem pairing (ℏ b s : ℝ) {h : ℝ → ℂ} (hh : Integrable h) :
    (∫ u, h u * w.potential ℏ (zoom b u s)) =
      I * κ ℏ * ∫ r, LightFront.unit (phase b s r) * w.amplitude r *
        ∫ u, LightFront.unit (-(Real.exp (2*π*s)*momentum r)*u) * h u := by
  let G (u r : ℝ) := h u * (LightFront.unit (-momentum r * zoom b u s) * w.amplitude r)
  have g : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod volume) := by
    have c : Continuous (fun p : ℝ × ℝ => LightFront.unit (-momentum p.2 * zoom b p.1 s)) := by
      unfold LightFront.unit momentum zoom
      fun_prop
    refine (hh.norm.mul_prod w.integrable.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact hh.aestronglyMeasurable.comp_fst.mul
        (c.aestronglyMeasurable.mul w.integrable.aestronglyMeasurable.comp_snd)
    simp only [Function.uncurry,G,norm_mul,unit_norm,one_mul,le_refl]
  have e (u : ℝ) : h u * w.potential ℏ (zoom b u s) = I * κ ℏ * ∫ r, G u r := by
    rw [potential,mul_left_comm,← integral_const_mul]
  simp_rw [e]
  rw [integral_const_mul,integral_integral_swap g]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [G]
  rw [show -momentum r * zoom b u s =
    phase b s r + -(Real.exp (2*π*s)*momentum r)*u by unfold phase zoom;ring,unit_add]
  ring

end Mode

end
end Theory.NullStress
