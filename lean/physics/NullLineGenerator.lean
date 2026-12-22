import math.NullLineGenerator
import physics.NullModularProbe
import physics.NullSharpSymbol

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

theorem contraction_eq {ℏ : ℝ} (h : 0 < ℏ) (p : Plane) (b s : ℝ) :
    v.contraction w ℏ p b s =
      I * ℏ / 2 * ((v.line p).matrix (w.line p) b s -
        conj ((w.line p).matrix (v.line p) b s)) := by
  let f := v.line p
  let g := w.line p
  have hs (x : Mode) : Integrable (fun u =>
      x.current ℏ u * x.potential ℏ (zoom b u s)) :=
    x.pairing_integrable ℏ b s (x.current_integrable ℏ)
  have ho (x y : Mode) : Integrable (fun u =>
      conj (x.current ℏ u) * y.potential ℏ (zoom b u s)) :=
    y.pairing_integrable ℏ b s (conjugate_int (x.current_integrable ℏ))
  let a := fun u => f.current ℏ u * f.potential ℏ (zoom b u s)
  let d := fun u => g.current ℏ u * g.potential ℏ (zoom b u s)
  let e := fun u => conj (f.current ℏ u) * g.potential ℏ (zoom b u s)
  let l := fun u => conj (g.current ℏ u) * f.potential ℏ (zoom b u s)
  have eq : v.contraction w ℏ p b s = ∫ u, (conj (a u)+e u) + (conj (l u)+d u) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [differentiated,symbol,a,d,e,l,f,g,map_mul,starRingEnd_self_apply,mul_add,add_mul]
    exact add_add_add_comm _ _ _ _
  have ia : Integrable a := hs f
  have id : Integrable d := hs g
  have ie : Integrable e := ho f g
  have il : Integrable l := ho g f
  have h₁ : Integrable (fun u => conj (a u) + e u) := (conjugate_int ia).add ie
  have h₂ : Integrable (fun u => conj (l u) + d u) := (conjugate_int il).add id
  rw [eq,integral_add h₁ h₂,
    integral_add (conjugate_int ia) ie,integral_add (conjugate_int il) id,
    integral_conj,integral_conj]
  unfold a e l d f g
  rw [Mode.same_sign,Mode.same_sign,Mode.opposite_sign _ _ h,Mode.opposite_sign _ _ h]
  simp only [map_zero,map_mul,map_div₀,map_ofNat,conj_I,conj_ofReal]
  ring

variable (C D : Cut)

theorem full_pairing {ℏ : ℝ} (h : 0 < ℏ) (s : ℝ) :
    (∫ p, v.contraction w ℏ p (residue C D p) s) =
      I * ℏ / 2 * (v.coefficient w C D s - v.coefficient w C D (-s)) := by
  simp_rw [v.contraction_eq w h]
  change (∫ p, I * ℏ / 2 * (v.elements w C D s p - conj (w.elements v C D s p))) = _
  rw [integral_const_mul,integral_sub (v.integrate w C D s).1 (conjugate_int (w.integrate v C D s).1),
    integral_conj,(v.integrate w C D s).2,(w.integrate v C D s).2]
  simp only [coefficient,inner_conj_symm]
  rw [← boost_transport D (label C v) (label C w) (-s),neg_neg]

end Core

end
end Theory.NullStress
