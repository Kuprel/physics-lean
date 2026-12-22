import math.NullSharpSymbol
import math.NullProbeBoost

/-!
# Full-line canonical pairing in each fiber

Before one-sided localization the integral is the difference of the
two one-particle boost matrix elements. This computation also fixes
the sign when the two halves of a null generator are exchanged.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Core

variable (v w : Core)

def contraction (ℏ : ℝ) (p : Plane) (b s : ℝ) :=
  ∫ u, v.differentiated w ℏ p u * v.symbol w ℏ p (zoom b u s)

def residue (C D : Cut) (p : Plane) := D.height p - C.height p

variable (C D : Cut)

theorem boost_transport (x y : One) (s : ℝ) :
    ⟪D.boostAt (-s) x,y⟫_ℂ = ⟪x,D.boostAt s y⟫_ℂ := by
  rw [Cut.boostAt_apply,Cut.boostAt_apply,
    ← D.T.symm.inner_map_map (D.T _) y,← D.T.symm.inner_map_map x (D.T _),
    D.T.symm_apply_apply,D.T.symm_apply_apply,mul_neg,U_move]

theorem boosted_label (s : ℝ) :
    ⇑(D.boostAt (-s) (label C v)) =ᵐ[volume] fun p =>
      LightFront.unit (momentum p.1 * C.height p.2) *
        (LightFront.unit (-(Mode.phase (residue C D p.2) s p.1)) * (v.line p.2).amplitude (π*s+p.1)) := by
  filter_upwards [boost_ae D s (label C v),
    (shift_preserve (2 * -s)).quasiMeasurePreserving.ae (C.T_ae v.vector),
    (shift_preserve (2 * -s)).quasiMeasurePreserving.ae v.realization] with p a b c
  rw [shift_neg] at b c
  rw [a,label,b,c,← mul_assoc,← unit_add,← mul_assoc,← unit_add,
    ← mul_assoc,← unit_add,momentum_shift]
  congr 2
  unfold Mode.phase residue
  ring

theorem matrix_ae (s : ℝ) :
    (fun p : LightFrontShell.Parameters =>
      ⟪D.boostAt (-s) (label C v) p,label C w p⟫_ℂ) =ᵐ[volume]
      fun p => conj ((v.line p.2).amplitude (π*s+p.1)) *
        LightFront.unit (Mode.phase (residue C D p.2) s p.1) * (w.line p.2).amplitude p.1 := by
  filter_upwards [v.boosted_label C D s,C.T_ae w.vector,w.realization] with p a b c
  rw [a,label,b,c,RCLike.inner_apply,map_mul,map_mul,unit_conj,unit_conj,neg_neg]
  have e := unit_neg (momentum p.1 * C.height p.2)
  linear_combination (conj ((v.line p.2).amplitude (π*s+p.1)) *
    LightFront.unit (Mode.phase (residue C D p.2) s p.1) * (w.line p.2).amplitude p.1) * e

def coefficient (s : ℝ) := ⟪label C v,D.boostAt s (label C w)⟫_ℂ

def elements (s : ℝ) (p : Plane) := (v.line p).matrix (w.line p) (residue C D p) s

theorem integrate (s : ℝ) :
    Integrable (v.elements w C D s) ∧ (∫ p, v.elements w C D s p) = v.coefficient w C D s := by
  have i : Integrable (fun p : LightFrontShell.Parameters =>
      ⟪D.boostAt (-s) (label C v) p,label C w p⟫_ℂ)
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := L2.integrable_inner _ _
  have g := i.congr (v.matrix_ae w C D s)
  refine ⟨g.integral_prod_right,?_⟩
  rw [coefficient,← boost_transport,L2.inner_def,integral_congr_ae (v.matrix_ae w C D s),
    Measure.volume_eq_prod ℝ Plane,integral_prod_symm _ g]
  rfl

end Core

end
end Theory.NullStress
