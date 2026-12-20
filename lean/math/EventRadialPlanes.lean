import math.EventRadialJet

/-!
# Curvature of a two-function spherical metric

The radial derivative of the extra function occurs in two
types of plane. It disappears from a specific combination of
these planes for a freely orbiting observer.
-/
namespace Theory.EventGeometry.Spherical.Radial.Jet
noncomputable section
open Matrix Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}
  {r u f fi d di s co cs k l e : A} (h : Jet δ r u f fi d di s co cs k l e)
variable (z : ∀ i : Fin 4, i ≠ 1 → δ i e = 0)
include h z

set_option maxHeartbeats 3000000 in
theorem plane (i j : Fin 4) (p : i < j) (a b : Fin 4) :
    curvature δ (gamma r u f fi d di s co cs k e) i j a b =
      planes u f d k l e i j * ((if a = i then metric r f (fi*di) s j b else 0) -
        (if a = j then metric r f (fi*di) s i b else 0)) := by
  have hu := h.radius_unit
  have hs := h.sine_unit
  have hf := h.unit
  have hd := h.inverse_radial
  rw [Schwarzschild.curvature_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (try simp at p) <;> fin_cases a <;> fin_cases b <;>
    simp [gamma,metric,planes,Derivation.leibniz,Derivation.leibniz_pow,
      h.radius,h.sine,h.cosine,h.base.toChart.reciprocal,h.first,h.second,h.base.inv_deriv,h.radial,h.di_deriv,
      h.base.toChart.cosecant,z 0 (by decide),z 2 (by decide),z 3 (by decide)] <;> grind

theorem components (i j a b : Fin 4) :
    curvature δ (leviCivita δ (metric r f (fi*di) s) (inverse u (f*d) fi cs)) i j a b =
      planes u f d k l e i j * ((if a = i then metric r f (fi*di) s j b else 0) -
        (if a = j then metric r f (fi*di) s i b else 0)) := by
  rw [h.levi]
  rcases lt_trichotomy i j with v | rfl | v
  · exact h.plane z i j v a b
  · rw [curvature_self,Matrix.zero_apply,sub_self,mul_zero]
  · rw [curvature_antisymm,Matrix.neg_apply,h.plane z j i v a b,symmetric]
    ring

end
end Theory.EventGeometry.Spherical.Radial.Jet
