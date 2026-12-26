import math.Schwarzschild

/-!
# Recovering the lapse from Einstein's equation

Work in the single-function ingoing spherical ansatz, with area coordinate
r and cross term 2 dv dr. The lapse is arbitrary and radial. Vacuum forces
the mass function r(1-f)/2 to be constant. Conversely the Schwarzschild
solution verifies the equation. This is a restricted uniqueness result,
without claiming the general Birkhoff theorem.
-/
namespace Theory.SphericalVacuum
open Matrix Curvature Schwarzschild
noncomputable section
variable {A : Type*} [CommRing A] [Algebra ℝ A]

abbrev Mat (A : Type*) := Matrix (Fin 4) (Fin 4) A
variable (δ : Fin 4 → Derivation ℝ A A)

theorem ricci_zero (Γ : Fin 4 → Mat A) (g gi : Mat A) (hg : gᵀ = g) (hi : g * gi = 1)
    (h : einstein δ Γ g gi = 0) : ricci δ Γ = 0 := by
  let c := (1/2 : ℝ) • Curvature.scalar δ Γ gi
  have he : ricci δ Γ = c • g := sub_eq_zero.mp h
  have hc : c + c = Curvature.scalar δ Γ gi := by
    unfold c
    rw [← add_smul]
    norm_num
  rw [Curvature.scalar, sum_inverse_eq_trace gi (inverse_symm _ _ hg hi), he,
    Matrix.mul_smul, inverse_left g gi hi, trace_smul, trace_one, smul_eq_mul] at hc
  norm_num at hc
  have hc' : c = -c := by linear_combination -hc
  rw [he,eq_zero_of_eq_neg hc',zero_smul]

variable (f q r u s co v : A)

def metricF : Mat A := !![-f, 1, 0, 0; 1, 0, 0, 0; 0, 0, r^2, 0; 0, 0, 0, r^2*s^2]
def inverseF : Mat A := !![0, 1, 0, 0; 1, f, 0, 0; 0, 0, u^2, 0; 0, 0, 0, u^2*v^2]

def symbols : Fin 4 → Mat A :=
  ![!![q, 0, 0, 0; q*f, -q, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; -q, 0, 0, 0; 0, 0, u, 0; 0, 0, 0, u],
    !![0, 0, -r, 0; 0, 0, -(r*f), 0; 0, u, 0, 0; 0, 0, 0, co*v],
    !![0, 0, 0, -(r*s^2); 0, 0, 0, -(r*f*s^2); 0, 0, 0, -(s*co);
      0, u, co*v, 0]]

omit [Algebra ℝ A] in
theorem metric_symmetry : (metricF f r s)ᵀ = metricF f r s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricF]

omit [Algebra ℝ A] in
theorem inverse (hr : r*u = 1) (hs : s*v = 1) :
    metricF f r s * inverseF f u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricF,inverseF,Matrix.mul_apply,Fin.sum_univ_four] <;> grind

omit [Algebra ℝ A] in
theorem torsion : TorsionFree (symbols f q r u s co v) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [symbols]

variable (H : Chart 0 r u s co v δ) (hf : ∀ i, δ i f = if i = 1 then 2*q else 0)
include H hf

theorem connection :
    leviCivita δ (metricF f r s) (inverseF f u v) = symbols f q r u s co v := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  symm
  funext a
  apply leviCivita_unique δ _ _ _ (metric_symmetry ..) (inverse _ _ _ _ _ hu hs)
    (torsion f q r u s co v)
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [symbols,metricF,Matrix.mul_apply,Fin.sum_univ_four,Derivation.leibniz,
      Derivation.leibniz_pow,H.radius,H.sine,hf] <;> grind

theorem angular :
    ricci δ (symbols f q r u s co v) 2 2 = 1 - f - r * (2*q) := by
  have hu := H.radius_unit
  have hs := H.sine_unit
  simp [ricci,curvature_apply,Fin.sum_univ_four,symbols,Derivation.leibniz,
    H.radius,H.cosine,H.cosecant,hf]
  grind


def massAspect : A := (1/2 : ℝ) • (r * (1-f))

theorem constant_mass
    (h : einstein δ (leviCivita δ (metricF f r s) (inverseF f u v))
        (metricF f r s) (inverseF f u v) = 0) :
    ∀ i, δ i (massAspect f r) = 0 := by
  have he := ricci_zero δ _ _ _ (metric_symmetry ..)
    (inverse _ _ _ _ _ H.radius_unit H.sine_unit) h
  rw [connection δ f q r u s co v H hf] at he
  have hθ := angular δ f q r u s co v H hf
  rw [he,Matrix.zero_apply] at hθ
  intro i
  rw [massAspect,Derivation.map_smul,Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,
    H.radius,hf,smul_eq_mul,smul_eq_mul]
  split_ifs
  · have heq : r * (0 - 2*q) + (1-f)*1 = 0 := by linear_combination -hθ
    rw [heq,smul_zero]
  · simp

omit H hf in
theorem reconstruct (hu : r*u = 1) : f = lapse (massAspect f r) u := by
  have h : 2 * massAspect f r = r * (1-f) := by
    rw [two_mul, massAspect,← add_smul]
    norm_num
  rw [lapse,h]
  linear_combination (1-f) * hu


omit H hf
open AntiDeSitter

abbrev Field := SmoothFn 4
def R : Field := expCoord 1 1
def U : Field := expCoord 1 (-1)
def vacuum (F : Field) :=
  einstein frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
    (metricF F R sine) (inverseF F U coshFn) = 0

/-- On the positive-radius chart the lapse is forced up to one real
constant. The reverse implication is the smooth Schwarzschild solution. -/
theorem vacuum_iff (F Q : Field) (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0) :
    vacuum F ↔ ∃ m : ℝ, F = lapse (constFn m) U := by
  constructor
  · intro h
    have chart : Chart 0 R U sine cosine coshFn frame := by
      simpa [constFn,R,U] using ingoing_smooth_chart 0
    have hd := constant_mass frame F Q R U sine cosine coshFn chart radial h
    have hz (i) : smoothD 4 i (massAspect F R) = 0 := by
      have hv := frame_chartCoord 0 i i
      rw [ite_eq_left rfl,frame_apply] at hv
      have hui := IsUnit.of_mul_eq_one _ hv
      exact hui.mul_left_cancel ((hd i).trans (mul_zero _).symm)
    obtain ⟨m,hm⟩ := smooth_constant _ hz
    refine ⟨m,?_⟩
    exact (reconstruct F R U chart.radius_unit).trans (by rw [hm]; rfl)
  · rintro ⟨m,rfl⟩
    have h := ingoing_smooth_einstein 1 m
    rw [one_mul] at h
    exact h

theorem horizon (F Q : Field) (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0)
    (he : vacuum F) :
    ∃ m : ℝ, ∀ x, F.val x = 0 ↔ R.val x = 2 * m := by
  obtain ⟨m,rfl⟩ := (vacuum_iff F Q radial).mp he
  refine ⟨m, fun x => ?_⟩
  have hr : (Real.exp (x 1)) ≠ 0 := (Real.exp_pos _).ne'
  rw [lapse, show (2 : SmoothFn 4) = constFn 2 from (map_ofNat _ 2).symm]
  simpa [lapse,R,U,constFn,expCoord,Real.exp_neg] using lapse_eq_zero_iff 1 m _ hr

end
end Theory.SphericalVacuum
