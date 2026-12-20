import math.EventSphericalJet

/-!
# Curvature of every plane for the one-function spherical chart

The radial two-plane uses half the second derivative. The mixed
planes see the first derivative, and the sphere sees the value.
-/

namespace Theory.EventGeometry.Spherical.Chart
noncomputable section
open Matrix Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}
  {r u f fi s co cs k l : A} (h : Chart δ r u f fi s co cs k l)
include h

set_option maxHeartbeats 2200000 in
theorem plane (i j : Fin 4) (p : i < j) (a b : Fin 4) :
    curvature δ (connection r u f fi s co cs k) i j a b =
      sectional u f k l i j * ((if a = i then metric r f fi s j b else 0) -
        (if a = j then metric r f fi s i b else 0)) := by
  have hu := h.radius_unit
  have hs := h.sine_unit
  have hf := h.unit
  rw [Schwarzschild.curvature_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (try simp at p) <;> fin_cases a <;> fin_cases b <;>
    simp [connection,metric,sectional,Derivation.leibniz,Derivation.leibniz_pow,
      h.radius,h.sine,h.cosine,h.toChart.reciprocal,h.first,h.second,h.inv_deriv,
      h.toChart.cosecant] <;> grind

theorem components (i j a b : Fin 4) :
    curvature δ (leviCivita δ (metric r f fi s) (inverse u f fi cs)) i j a b =
      sectional u f k l i j * ((if a = i then metric r f fi s j b else 0) -
        (if a = j then metric r f fi s i b else 0)) := by
  rw [h.levi]
  rcases lt_trichotomy i j with v | rfl | v
  · exact h.plane i j v a b
  · rw [curvature_self,Matrix.zero_apply,sub_self,mul_zero]
  · rw [curvature_antisymm,Matrix.neg_apply,h.plane j i v a b,symmetric]
    ring

theorem angular_ricci :
    ricci δ (leviCivita δ (metric r f fi s) (inverse u f fi cs)) 2 2 = 1-f-2*r*k := by
  rw [Schwarzschild.ricci_of_sectional δ _ _ _ (fun a b i j => h.components i j a b) 2 2]
  simp [metric,sectional,Fin.sum_univ_four]
  have a := h.radius_unit
  grind

end
end Theory.EventGeometry.Spherical.Chart
