import FromAxioms.QEDMagnetic
import FromAxioms.Spin

/-!
# The Dirac magnetic moment

Use the symmetric gauge for a uniform magnetic field in the z direction,
in units ℏ = 1. The spin operator acts by the same spin-half matrix on
both Weyl components. We keep the term quadratic in the field throughout.
-/

namespace FromAxioms.DiracMoment

open Matrix Complex
open FromAxioms.Curvature (Commuting)
open FromAxioms.Maxwell (fieldStrength)
open FromAxioms.QEDGauge FromAxioms.QEDMagnetic

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A)

def potential (B x y : A) : Fin 4 → A :=
  ![0, -(ι (1/2) * B * y), ι (1/2) * B * x, 0]

def orbital (x y : A) (ψ : Spinor A) : Spinor A :=
  fun i => -ι I * (x * δ 2 (ψ i) - y * δ 1 (ψ i))

def spin (ψ : Spinor A) : Spinor A :=
  let s := Spin.Sz.map ι
  let u := s *ᵥ ![ψ 0, ψ 1]
  let v := s *ᵥ ![ψ 2, ψ 3]
  ![u 0, u 1, v 0, v 1]

omit [Algebra ℝ A] in
private lemma half : 2 * ι (1/2) = 1 := by
  rw [← map_ofNat ι 2, ← map_mul, show (2 : ℂ) * (1/2) = 1 by norm_num, map_one]

omit [Algebra ℝ A] in
private lemma imaginary : (ι I)^2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]

omit [Algebra ℝ A] in
/-- The magnetic Clifford pair gives two copies of the Pauli spin operator. -/
theorem clifford_spin (ψ : Spinor A) :
    (-ι I) • ((gamma ι 1 * gamma ι 2) *ᵥ ψ) = (2 : A) • spin ι ψ := by
  funext i
  fin_cases i <;>
    simp [spin, Spin.Sz, Spin.σz, gamma, Soft.gam, Soft.g1, Soft.g2,
      Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring_nf <;> simp [imaginary, mul_assoc, show ι (2:ℂ)⁻¹ * 2 = 1 by
      rw [mul_comm, ← one_div, half]]

variable {x y B q : A}
variable (hι : ∀ μ z, δ μ (ι z) = 0)
variable (hx : ∀ μ, δ μ x = if μ = 1 then 1 else 0)
variable (hy : ∀ μ, δ μ y = if μ = 2 then 1 else 0)
variable (hB : ∀ μ, δ μ B = 0) (hq : ∀ μ, δ μ q = 0)

include hι hx hy hB in
theorem uniform (μ ν : Fin 4) :
    fieldStrength δ (potential ι B x y) μ ν =
      if μ = 1 ∧ ν = 2 then B else if μ = 2 ∧ ν = 1 then -B else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [-one_div, potential, Derivation.leibniz, hι, hB, hx, hy]
  · linear_combination B * half ι
  · linear_combination -B * half ι

/-- The uncoupled wave operator for the mostly positive metric. -/
def freeWave (ψ : Spinor A) : Spinor A :=
  fun i => -δ 0 (δ 0 (ψ i)) + δ 1 (δ 1 (ψ i)) + δ 2 (δ 2 (ψ i)) + δ 3 (δ 3 (ψ i))

def quadratic (q B x y : A) := (q * B * ι (1/2))^2 * (x^2 + y^2)

include hι hx hy hB hq in
theorem orbital_term (ψ : Spinor A) :
    wave δ (ι I * q) (potential ι B x y) ψ =
      freeWave δ ψ + (q * B) • orbital δ ι x y ψ - quadratic ι q B x y • ψ := by
  funext i
  simp [-one_div, wave, freeWave, orbital, quadratic, D, cov, potential,
    Derivation.leibniz, hι, hx, hy, hq, hB]
  linear_combination
    (ι I * q * B * (y * δ 1 (ψ i) - x * δ 2 (ψ i))) * half ι +
    ((q * B * ι (1/2))^2 * (x^2 + y^2) * ψ i) * imaginary ι

include hι hx hy hB hq in
/-- The coefficient of spin relative to orbital angular momentum is two. -/
theorem g_two (hδ : Commuting δ) (ψ : Spinor A) :
    dirac δ ι (ι I * q) (potential ι B x y)
        (dirac δ ι (ι I * q) (potential ι B x y) ψ) =
      freeWave δ ψ + (q * B) • (orbital δ ι x y ψ + (2 : A) • spin ι ψ) -
        quadratic ι q B x y • ψ := by
  have hc : ∀ μ, δ μ (ι I * q) = 0 := by
    intro μ
    simp [Derivation.leibniz, hι, hq]
  rw [dirac_square δ ι hδ hι _ hc, orbital_term δ ι hι hx hy hB hq]
  simp only [fieldTerm, uniform δ ι hι hx hy hB, Fin.reduceEq, ↓reduceIte,
    and_self, false_and, true_and, mul_zero, zero_smul, add_zero]
  rw [← neg_mul, mul_assoc (-ι I) q, mul_comm (-ι I), mul_smul (q * B) (-ι I),
    clifford_spin, smul_add]
  abel

include hι hx hy hB hq in
theorem equation (hδ : Commuting δ) (m : A) (hm : ∀ μ, δ μ m = 0)
    (ψ : Spinor A) (hψ : dirac δ ι (ι I * q) (potential ι B x y) ψ = -m • ψ) :
    freeWave δ ψ + (q * B) • (orbital δ ι x y ψ + (2 : A) • spin ι ψ) -
      quadratic ι q B x y • ψ = m^2 • ψ := by
  rw [← g_two δ ι hι hx hy hB hq hδ, squared_solution δ ι _ _ _ hm _ hψ]

end
end FromAxioms.DiracMoment
