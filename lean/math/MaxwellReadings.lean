import math.PhotonField
import math.StaticExperiments

/-!
# Smeared field strengths on a single polynomial domain

Both chiral components use arbitrary spacetime Schwartz tests. The scan
resolves creation and absorption on the null cone and calibrates the
antisymmetric one-particle signal against a causal wave response.
The polynomial representation, covariance, source-free equations and
commutator on every finite-particle vector are then consequences.
-/
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare
open scoped SchwartzMap

namespace MaxwellReadings

abbrev Test := Bool → Fin 2 → Fin 2 → 𝓢(Four, ℂ)
abbrev Point := MaxwellPackets.Point

def matrixAt (f : Test) (b : Bool) (x : Four) : Mat := of fun i j => f b i j x
def sheet (b : Bool) (x : Point) :=
  if b then PhotonPolarization.spinor x else star (PhotonPolarization.spinor x)

def fourier (f : Test) (b : Bool) (s : ℝ) (p : Point) : Mat :=
  let k := MassiveModes.momentum 0 (SpinorPackets.angle p) p.1
  of fun i j => ∫ x, f b i j x *
    Complex.exp (((s * (k ⬝ᵥ (Gauge.metric *ᵥ x)) : ℝ) : ℂ) * Complex.I)

def amplitude (f : Test) (b : Bool) (s : ℝ) (p : Point) :=
  trace (fourier f b s p * strength (sheet b p))

def occupied (f : Test) (x : Four) : Prop := ∃ b, matrixAt f b x ≠ 0
def separated (f g : Test) : Prop :=
  ∀ x y, occupied f x → occupied g y → 0 < SpinStatistics.interval (x-y)

/-- Fourier symbol of the divergence test on each chirality. Raising
the two spinor indices of the null momentum gives its adjugate. -/
def divergence (f : Test) : Prop :=
  ∀ b s, s = 1 ∨ s = -1 → ∀ᵐ p ∂MaxwellPackets.μ,
    ∃ M : Mat, fourier f b s p = M * (momentum (sheet b p)).adjugate

def spin (g : Lifted) (b : Bool) :=
  if b then mat g.linear else (mat g.linear).map (starRingEnd ℂ)

structure Detector where
  emit : Test →ₗ[ℂ] One
  absorb : Test →ₗ[ℂ] Module.Dual ℂ One
  change : Lifted →* (Test ≃ₗ[ℂ] Test)
  carry : Lifted →* (One ≃ₗ[ℂ] One)
end MaxwellReadings
open MaxwellReadings

namespace MaxwellReadings
open SymmetricAlgebra
variable {D : Detector}

def operator (D : Detector) (f : Test) : Operator := field (D.absorb f) (D.emit f)

theorem linear_lower (u v : Module.Dual ℂ One) (a : ℂ) (p : PhotonField.State) :
    lower (a • u + v) p = a • lower u p + lower v p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι w => simp [Algebra.smul_def]
  | add p q hp hq => simp only [map_add,hp,hq,smul_add]; abel
  | mul p q hp hq =>
    simp only [Derivation.leibniz,smul_eq_mul,hp,hq,Algebra.smul_def]
    ring

theorem superpose (D : Detector) (a : ℂ) (f g : Test) :
    operator D (a • f + g) = a • operator D f + operator D g := by
  ext p
  simp only [operator,LinearMap.add_apply,LinearMap.smul_apply,apply_field,
    map_add,map_smul,linear_lower,add_mul,smul_mul_assoc,smul_add]
  abel

def strengthField (D : Detector) : Test →ₗ[ℂ] Operator where
  toFun := operator D
  map_add' f g := by simpa using superpose D 1 f g
  map_smul' a f := by
    have zero : operator D 0 = 0 := by
      have e := superpose D 1 0 0
      simpa using e
    simpa [zero] using superpose D a f 0

/-- The same lift acts on polynomials of every degree. -/
def transform (D : Detector) (g : Lifted) : PhotonField.State →ₐ[ℂ] PhotonField.State :=
  SymmetricAlgebra.lift ((ι ℂ One).comp (D.carry g).toLinearMap)

theorem generator (D : Detector) (g : Lifted) (v : One) :
    transform D g (ι ℂ One v) = ι ℂ One (D.carry g v) := by
  rw [transform,lift_ι_apply]; rfl

theorem composition (D : Detector) (g k : Lifted) :
    transform D (g*k) = (transform D g).comp (transform D k) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change transform D (g*k) (ι ℂ One v) = transform D g (transform D k (ι ℂ One v))
  rw [generator,generator,generator,map_mul]
  rfl

theorem identity (D : Detector) : transform D 1 = AlgHom.id ℂ PhotonField.State := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change transform D 1 (ι ℂ One v) = ι ℂ One v
  rw [generator,map_one]
  rfl

theorem transverse {f : Test} (hf : divergence f) (b : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ᵐ p ∂MaxwellPackets.μ, amplitude f b s p = 0 := by
  filter_upwards [hf b s hs] with p hp
  obtain ⟨M,e⟩ := hp
  rw [amplitude,e,mul_assoc,MaxwellModes.maxwell,mul_zero,trace_zero]
end MaxwellReadings
end
end Theory
