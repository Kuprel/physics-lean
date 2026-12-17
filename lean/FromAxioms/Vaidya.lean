import FromAxioms.SphericalVacuum

/-!
# A spherical pulse on a de Sitter background

In coordinates (v,r,θ,φ) use −f dv² + 2 dv dr + r² dΩ². The function m
is the geometrized mass and w its v derivative. No inverse of f is used.
The sign of v can be chosen as advanced time or minus retarded time.
-/
namespace FromAxioms.Vaidya
noncomputable section
open Matrix Curvature Schwarzschild SphericalVacuum

variable {A : Type*} [CommRing A]

def factor (m l r u : A) := 1 - 2*m*u - l*r^2

/-- q = ∂ᵣf/2 and p = −∂ᵥf/2. -/
def gamma (f q p r u s co z : A) : Fin 4 → Mat A :=
  ![!![q, 0, 0, 0; q*f+p, -q, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; -q, 0, 0, 0; 0, 0, u, 0; 0, 0, 0, u],
    !![0, 0, -r, 0; 0, 0, -(r*f), 0; 0, u, 0, 0; 0, 0, 0, co*z],
    !![0, 0, 0, -(r*s^2); 0, 0, 0, -(r*f*s^2); 0, 0, 0, -(s*co);
      0, u, co*z, 0]]

def beam : Mat A := fun i j => if i = 0 ∧ j = 0 then 1 else 0

theorem torsion (f q p r u s co z : A) : TorsionFree (gamma f q p r u s co z) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [gamma]

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A} {m w l r u s co z : A}

/-- Only the mass varies along the null coordinate. -/
structure Data (δ : Fin 4 → Derivation ℝ A A) (m w l r u s co z : A) : Prop where
  chart : Chart l r u s co z δ
  mass : ∀ i, δ i m = if i = 0 then w else 0
  radial : δ 1 w = 0

namespace Data

variable (H : Data δ m w l r u s co z)
include H

theorem df (i : Fin 4) : δ i (factor m l r u) =
    if i = 0 then -(2*w*u) else if i = 1 then 2*(m*u^2-l*r) else 0 := by
  fin_cases i <;>
    simp [factor, deriv_two, Derivation.leibniz, Derivation.leibniz_pow, H.mass, H.chart.mass,
      H.chart.radius, H.chart.reciprocal] <;> ring

theorem connection :
    leviCivita δ (metricF (factor m l r u) r s) (inverseF (factor m l r u) u z) =
      gamma (factor m l r u) (m*u^2-l*r) (w*u) r u s co z := by
  have hu := H.chart.radius_unit
  have hs := H.chart.sine_unit
  symm
  funext a
  apply leviCivita_unique δ _ _ _ (metric_symmetry ..) (SphericalVacuum.inverse _ _ _ _ _ hu hs)
    (torsion _ _ _ _ _ _ _ _)
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, metricF, Matrix.mul_apply, Fin.sum_univ_four, Derivation.leibniz,
      Derivation.leibniz_pow, H.chart.radius, H.chart.sine, H.df] <;> grind

set_option maxHeartbeats 1600000 in
theorem ricci_tensor :
    ricci δ (leviCivita δ (metricF (factor m l r u) r s) (inverseF (factor m l r u) u z)) =
      (3*l) • metricF (factor m l r u) r s + (2*w*u^2) • beam := by
  have hu := H.chart.radius_unit
  have hs := H.chart.sine_unit
  rw [H.connection]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci, curvature_apply, Fin.sum_univ_four, gamma, beam, metricF,
      Derivation.leibniz, Derivation.leibniz_pow, H.mass, H.radial, H.chart.mass,
      H.chart.radius, H.chart.reciprocal, H.chart.sine, H.chart.cosine,
      H.chart.cosecant, H.df] <;> try unfold factor
  all_goals grind

/-- Angular sectional curvature times gφφ. This includes the mass even in
the exterior region, where the Ricci tensor only sees the background. -/
theorem angular :
    curvature δ (leviCivita δ (metricF (factor m l r u) r s)
      (inverseF (factor m l r u) u z)) 2 3 2 3 =
      (l + 2*m*u^3) * (r^2*s^2) := by
  have hu := H.chart.radius_unit
  have hs := H.chart.sine_unit
  rw [H.connection]
  simp [curvature_apply, Fin.sum_univ_four, gamma, Derivation.leibniz,
    H.chart.sine, H.chart.cosine, factor]
  grind

theorem einstein_tensor :
    let g := metricF (factor m l r u) r s
    let h := inverseF (factor m l r u) u z
    einstein δ (leviCivita δ g h) g h + (3*l) • g = (2*w*u^2) • beam := by
  intro g h
  have hi : g * h = 1 := SphericalVacuum.inverse _ _ _ _ _ H.chart.radius_unit H.chart.sine_unit
  have hg : gᵀ = g := metric_symmetry ..
  have hz : (h * beam).trace = 0 := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
    simp [h, inverseF, beam]
  have sc : Curvature.scalar δ (leviCivita δ g h) h = 4 * (3*l) := by
    rw [Curvature.scalar, sum_inverse_eq_trace h (inverse_symm g h hg hi), H.ricci_tensor,
      mul_add, Matrix.mul_smul, Matrix.mul_smul, inverse_left g h hi, trace_add,
      trace_smul, trace_smul, hz, smul_zero, add_zero, trace_one, smul_eq_mul]
    norm_num
    ring
  have half : (1/2 : ℝ) • (4 * (3*l)) = 3*l + 3*l := by
    rw [show 4 * (3*l) = (2 : ℝ) • (3*l + 3*l) by rw [two_smul]; ring, smul_smul]
    norm_num
  rw [einstein, sc, half, H.ricci_tensor, add_smul]
  abel

end Data
end
end FromAxioms.Vaidya
