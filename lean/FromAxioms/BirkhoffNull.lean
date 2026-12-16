import FromAxioms.Curvature

/-!
# Birkhoff in double-null coordinates

The local spherical chart has metric −2 F du dv + r² dΩ². Neither r
nor F is presumed to depend on a single coordinate. The radius and
null metric coefficient are nonzero on this patch of spherical orbits.
The angular chart avoids the poles. No derivative of r is inverted.
-/

namespace FromAxioms.Birkhoff
noncomputable section
open Matrix Curvature

abbrev Mat (A : Type*) := Matrix (Fin 4) (Fin 4) A
variable {A : Type*} [CommRing A] [Algebra ℝ A]

structure Patch (A : Type*) [CommRing A] [Algebra ℝ A] where
  D : Fin 4 → Derivation ℝ A A
  comm : Commuting D
  F : A
  B : A
  r : A
  u : A
  s : A
  c : A
  v : A
  fb : F * B = 1
  ru : r * u = 1
  sv : s * v = 1
  circle : s^2 + c^2 = 1
  sine : ∀ i, D i s = if i = 2 then c else 0
  cosine : ∀ i, D i c = if i = 2 then -s else 0
  rθ : D 2 r = 0
  rφ : D 3 r = 0
  Fθ : D 2 F = 0
  Fφ : D 3 F = 0

namespace Patch
variable (X : Patch A)
def p := X.D 0 X.r
def q := X.D 1 X.r
def a := X.D 0 X.F * X.B
def d := X.D 1 X.F * X.B
def g : Mat A := !![0,-X.F,0,0; -X.F,0,0,0; 0,0,X.r^2,0; 0,0,0,X.r^2*X.s^2]
def gi : Mat A := !![0,-X.B,0,0; -X.B,0,0,0; 0,0,X.u^2,0; 0,0,0,X.u^2*X.v^2]
def Γ : Fin 4 → Mat A :=
  ![!![X.a,0,0,0;0,0,0,0;0,0,X.u*X.p,0;0,0,0,X.u*X.p],
    !![0,0,0,0;0,X.d,0,0;0,0,X.u*X.q,0;0,0,0,X.u*X.q],
    !![0,0,X.r*X.q*X.B,0;0,0,X.r*X.p*X.B,0;X.u*X.p,X.u*X.q,0,0;0,0,0,X.c*X.v],
    !![0,0,0,X.r*X.q*X.B*X.s^2;0,0,0,X.r*X.p*X.B*X.s^2;0,0,0,-X.s*X.c;
       X.u*X.p,X.u*X.q,X.c*X.v,0]]

theorem symm : X.gᵀ = X.g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g]

theorem inv : X.g * X.gi = 1 := by
  have hr := X.ru
  have hs := X.sv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g,gi,Matrix.mul_apply, Fin.sum_univ_four,X.fb] <;> grind

theorem torsion : TorsionFree X.Γ := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Γ]

set_option maxHeartbeats 600000 in
theorem connection : leviCivita X.D X.g X.gi = X.Γ := by
  symm
  funext i
  apply leviCivita_unique _ _ _ _ X.symm X.inv X.torsion
  have hr := X.ru
  have hs := X.sv
  have hf := X.fb
  intro j
  ext k l
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [g, Γ, Matrix.mul_apply, Fin.sum_univ_four, a,d,p,q, Derivation.leibniz_pow,
      X.sine,X.Fθ,X.Fφ,X.rθ,X.rφ] <;> grind

theorem reciprocal (D : Derivation ℝ A A) (x y : A) (h : x*y = 1) :
    D y = -(y^2 * D x) := by
  have e := congrArg D h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at e
  linear_combination y * e - D y * h

theorem du (i : Fin 4) : X.D i X.u = -(X.u^2 * X.D i X.r) := reciprocal _ _ _ X.ru
theorem dB (i : Fin 4) : X.D i X.B = -(X.B^2 * X.D i X.F) := reciprocal _ _ _ X.fb
theorem dv (i : Fin 4) : X.D i X.v = -(X.v^2 * X.D i X.s) := reciprocal _ _ _ X.sv

theorem mixed : X.D 0 X.q = X.D 1 X.p := X.comm 0 1 _

theorem ric00 : ricci X.D X.Γ 0 0 = 2*X.u*(X.a*X.p-X.D 0 X.p) := by
  simp [ricci, curvature, Γ, dMat_apply, Matrix.mul_apply, Fin.sum_univ_four, X.du, p]
  ring

theorem ric11 : ricci X.D X.Γ 1 1 = 2*X.u*(X.d*X.q-X.D 1 X.q) := by
  simp [ricci, curvature, Γ, dMat_apply, Matrix.mul_apply, Fin.sum_univ_four, X.du, q]
  ring

theorem ric01 : ricci X.D X.Γ 0 1 = -X.D 1 X.a - 2*X.u*X.D 1 X.p := by
  simp [ricci, curvature, Γ, dMat_apply, Matrix.mul_apply, Fin.sum_univ_four, X.du, q]
  ring

theorem ric22 : ricci X.D X.Γ 2 2 =
    1 + 2*X.B*(X.p*X.q + X.r * X.D 1 X.p) := by
  have hr := X.ru
  have hs := X.sv
  have h0 : X.D 0 X.r = X.p := rfl
  have h1 : X.D 1 X.r = X.q := rfl
  simp [ricci, curvature, Γ, dMat_apply, Matrix.mul_apply, Fin.sum_univ_four, X.dB, X.dv,
    X.cosine,X.sine, X.mixed, a, d, h0, h1]
  grind

end Patch

end
end FromAxioms.Birkhoff

/-!
# The vacuum equations fix the mass

μ is twice the Schwarzschild mass. The two quotient coordinates are
numbered 0, 1. The result is local on any connected double-null rectangle.
-/
namespace FromAxioms.Birkhoff.Patch
noncomputable section
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A] (X : Patch A)

def vacuum := ricci X.D (leviCivita X.D X.g X.gi) = 0
def twiceMass := X.r * (1+2*X.B*X.p*X.q)

structure Equations : Prop where
  uu : X.D 0 X.p = X.a * X.p
  vv : X.D 1 X.q = X.d * X.q
  uv : X.D 1 X.a = -2*X.u*X.D 1 X.p
  angular : 1 + 2*X.B*(X.p*X.q + X.r * X.D 1 X.p) = 0

theorem equations (hv : X.vacuum) : X.Equations := by
  rw [vacuum, X.connection] at hv
  have htwo : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ A)
  have hc := htwo.mul (IsUnit.of_mul_eq_one _ (mul_comm X.u X.r |>.trans X.ru))
  constructor
  · have h := X.ric00.symm
    rw [hv,Matrix.zero_apply] at h
    exact (sub_eq_zero.mp (hc.mul_left_cancel (h.trans (mul_zero _).symm))).symm
  · have h := X.ric11.symm
    rw [hv,Matrix.zero_apply] at h
    exact (sub_eq_zero.mp (hc.mul_left_cancel (h.trans (mul_zero _).symm))).symm
  · have h := X.ric01
    rw [hv, Matrix.zero_apply] at h
    linear_combination h
  · rw [← X.ric22, hv, Matrix.zero_apply]

theorem constant_mass (h : X.Equations) :
    X.D 0 X.twiceMass = 0 ∧ X.D 1 X.twiceMass = 0 := by
  have h0 : X.D 0 X.r = X.p := rfl
  have h1 : X.D 1 X.r = X.q := rfl
  constructor
  · simp only [twiceMass, Derivation.leibniz, smul_eq_mul, map_add, h0, h.uu, X.mixed,
      Derivation.map_one_eq_zero, two_mul, X.dB, a]
    linear_combination X.p * h.angular
  · simp only [twiceMass, Derivation.leibniz, smul_eq_mul, map_add, h1, h.vv,
      Derivation.map_one_eq_zero, two_mul, X.dB, d]
    linear_combination X.q * h.angular

theorem angular (h : X.Equations) :
    2 * (X.p*X.q + X.r * X.D 1 X.p) = -X.F := by
  linear_combination X.F * h.angular - 2*(X.p*X.q + X.r * X.D 1 X.p)*X.fb

theorem product (μ : A) (hm : X.twiceMass = μ) :
    2 * X.p * X.q = X.F * (μ * X.u - 1) := by
  rw [← hm,twiceMass]
  linear_combination -(X.F*(1 + 2*X.B*X.p*X.q))*X.ru - 2*X.p*X.q*X.fb

theorem mixed_rate (h : X.Equations) (μ : A) (hm : X.twiceMass = μ) :
    2 * X.D 1 X.p = -(X.F * μ * X.u^2) := by
  linear_combination X.u * X.angular h - X.u * X.product μ hm - 2 * X.D 1 X.p * X.ru

theorem reciprocal_rates (h : X.Equations) :
    X.D 0 (X.B*X.p) = 0 ∧ X.D 1 (X.B*X.q) = 0 := by
  simp only [Derivation.leibniz, smul_eq_mul, h.uu, h.vv, X.dB, a, d]
  constructor <;> ring

end
end FromAxioms.Birkhoff.Patch
