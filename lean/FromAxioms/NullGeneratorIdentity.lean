import FromAxioms.NullModeDerivative

/-!
# Modular generator normalization

At finite boost parameter the full-line canonical pairing is the
antisymmetric part of the one-particle matrix coefficient. Its
derivative is exactly the matrix element of i times the derivative
of the modular group on coherent vectors. This fixes the normalization
of the right-hand localization independently of any entropy bound.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Core

variable (v w : Core) (C D : Cut)

theorem coefficient_zero : v.coefficient w C D 0 = ⟪label C v,label C w⟫_ℂ := by
  rw [coefficient,Cut.boostAt_apply,mul_zero,U_zero,D.T.apply_symm_apply]

theorem flow_matrix (B : Region) (m t s : ℝ) :
    ⟪state C v,(B.motion C m).about t s (state C w)⟫_ℂ =
      ⟪state C v,state C w⟫_ℂ * exp (v.coefficient w C (B.moveBy C t) s -
        v.coefficient w C (B.moveBy C t) 0) := by
  rw [state,state,B.vacuum_boost,C.coherent_inner,C.coherent_inner,
    LinearIsometry.inner_map_map,coefficient_zero,coefficient,← exp_add]
  congr 1
  ring

def full (ℏ s : ℝ) :=
  ⟪state C v,state C w⟫_ℂ / ℏ *
    ∫ p, v.contraction w ℏ p (residue C D p) s

theorem finite_time {ℏ : ℝ} (h : 0 < ℏ) (s : ℝ) :
    v.full w C D ℏ s = ⟪state C v,state C w⟫_ℂ * (I / 2) *
      (v.coefficient w C D s - v.coefficient w C D (-s)) := by
  rw [full,v.full_pairing w C D h]
  field_simp [h.ne']
  <;> ring

theorem full_derivative {ℏ : ℝ} (h : 0 < ℏ) {d : ℂ}
    (a : HasDerivAt (v.coefficient w C D) d 0) :
    HasDerivAt (v.full w C D ℏ) (I * (⟪state C v,state C w⟫_ℂ * d)) 0 := by
  have e : HasDerivAt (fun s => v.coefficient w C D (-s)) (-d) 0 := by
    have j : HasDerivAt (v.coefficient w C D) d (-(0:ℝ)) := by simpa
    simpa [Function.comp_def] using j.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  rw [funext (v.finite_time w C D h)]
  convert! (a.sub e).const_mul (⟪state C v,state C w⟫_ℂ * (I/2)) using 1
  ring

theorem generator_identity {ℏ : ℝ} (h : 0 < ℏ) (B : Region) (m t : ℝ) :
    HasDerivAt (v.full w C (B.moveBy C t) ℏ)
      (I * deriv (fun s => ⟪state C v,(B.motion C m).about t s (state C w)⟫_ℂ) 0) 0 := by
  have a := coefficient_diff C B t v w
  have d := ((a.hasDerivAt.sub_const (v.coefficient w C (B.moveBy C t) 0)).cexp).const_mul
    ⟪state C v,state C w⟫_ℂ
  simp_rw [v.flow_matrix w C B m t]
  rw [d.deriv,sub_self,exp_zero,one_mul]
  exact v.full_derivative w C _ h a.hasDerivAt

theorem sharp_orbit (ℏ : ℝ) (z : ℂ) (s u a : ℝ) :
    HasDerivAt (fun b =>
      limUnder atTop (fun n => matrixNormal C (probe C ℏ z b 0 n)
        (probe C ℏ z (zoom a u s) (π*s) n) (label C v) (label C w)))
      (⟪state C v,state C w⟫_ℂ * v.differentiated w ℏ (z.re,z.im) u *
        v.symbol w ℏ (z.re,z.im) (zoom a u s)).re u := by
  simp_rw [fun b => (v.sharp_matrix w C ℏ z b (zoom a u s) (π*s)).limUnder_eq]
  exact real_part_deriv (((v.field_deriv w ℏ (z.re,z.im) u).const_mul _).mul_const _)

end Core

end
end FromAxioms.NullStress
