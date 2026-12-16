import FromAxioms.CollapseRays
import FromAxioms.QuantumField

/-!
# Occupation of the escaping partial wave

Smear the conjugate of an outgoing wave, so its stationary Fourier
support has negative sign. With no ray escaping from the far side,
the data there are zero. Pair the conjugated packet against each of
the two positive affine-frequency modes. These are the two creation
coefficients. Ordinary positive-frequency reflection contributes only
annihilation operators. Compute the number in the incoming Fock vacuum.
-/
namespace FromAxioms.CollapseQuanta
open QuantumField MvPolynomial RindlerProduct RindlerMixing
open scoped ComplexConjugate
noncomputable section

def destroy (a b c d e : ℂ) : Module.End ℂ (Fock ℕ) :=
  (a • fockLower 0 + b • fockLower 1 + c • fockLower 2) +
    (d • fockRaise 0 + e • fockRaise 1)

def create (a b c d e : ℂ) : Module.End ℂ (Fock ℕ) :=
  (conj a • fockRaise 0 + conj b • fockRaise 1 + conj c • fockRaise 2) +
    (conj d • fockLower 0 + conj e • fockLower 1)

def number (a b c d e : ℂ) : ℝ :=
  (constantCoeff ((create a b c d e * destroy a b c d e) 1)).re

theorem vacuum (a b c d e : ℂ) : number a b c d e = ‖d‖^2 + ‖e‖^2 := by
  simp only [number,Module.End.mul_apply,destroy,LinearMap.add_apply,LinearMap.smul_apply,
    fockLower_one,smul_zero,zero_add,fockRaise_apply,mul_one,create,map_add,map_smul]
  simp [fockLower_apply,pderiv_X,constantCoeff_smul,Complex.mul_conj',← Complex.ofReal_pow]

theorem incoming (a b c : ℂ) : number a b c 0 0 = 0 := by simp [vacuum]

def positive (s : ℝ) (g : Test) :=
  kg (side s false false) (packet g) + kg (side s false true) (packet 0)

def partner (s : ℝ) (g : Test) :=
  kg (side s true true) (packet 0) + kg (side s true false) (packet g)

def occupation (s : ℝ) (g : Test) (a b c : ℂ) :=
  number a b c (positive s g) (partner s g)

theorem pair {s : ℝ} (hs : 0 < s) (g : Test) (a b c : ℂ) :
    occupation s g a b c = (α s)^2 * ‖coefficient g s‖^2 +
      (β s)^2 * ‖coefficient g (-s)‖^2 := by
  have hz (t : ℝ) : coefficient 0 t = 0 := by
    simp [coefficient,Real.fourier_real_eq]
  have h₁ : positive s g = α s * coefficient g s := by
    simpa [positive,hz] using projection hs false g 0
  have h₂ : partner s g = -(β s * coefficient g (-s)) := by
    simpa [partner,hz] using projection hs true 0 g
  rw [occupation,vacuum,h₁,h₂,norm_neg,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos hs).1,abs_of_pos (pos hs).2,mul_pow,mul_pow]

end
end FromAxioms.CollapseQuanta
