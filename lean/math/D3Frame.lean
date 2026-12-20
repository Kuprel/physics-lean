import math.D3Gram
import Mathlib.LinearAlgebra.Vandermonde

/-!
# An orthonormal frame and finite interpolation

Both the integrated form and the wave functions come from the
two-chart description. Evaluating at N+1 distinct points suffices
to recover all amplitudes linearly. This will allow quantization
in several variables without exchanging any derivatives with
integrals over the other variables.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate

abbrev Slot (N : ℕ) := Fin (N+1)

def factor {N : ℕ} (j : Slot N) : ℂ := Real.sqrt (N.choose j.val)
def monomial {N : ℕ} (j : Slot N) (z : ℂ) := factor j * z^j.val

def frame {N : ℕ} (a : Slot N → ℂ) := express (fun j => a j * factor j)

def points (N : ℕ) (i : Slot N) : ℂ := i.val

def inverse (N : ℕ) := (vandermonde (points N))⁻¹

def weights {N : ℕ} (j i : Slot N) := inverse N j i / factor j

def decode (N : ℕ) (f : ℂ → ℂ) (j : Slot N) := ∑ i, weights j i * f (points N i)

variable {N : ℕ}

theorem factor_ne (j : Slot N) : factor j ≠ 0 := by
  have h := Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem factor_sq (j : Slot N) : conj (factor j) * factor j = N.choose j.val := by
  rw [factor,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

theorem frame_sum (a : Slot N → ℂ) (z : ℂ) : frame a z = ∑ i, a i * monomial i z := by
  simp only [frame,express,monomial,mul_assoc]

theorem frame_gram (a b : Slot N → ℂ) :
    gram N (frame a) (frame b) = ∑ j, conj (a j) * b j := by
  rw [frame,frame,gram_formula]
  apply Finset.sum_congr rfl
  intro j _
  have p : (N.choose j.val:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  rw [map_mul,div_eq_iff p,← factor_sq]
  ring

theorem in_frame (a : Slot N → ℂ) : Quantized N (frame a) :=
  wavefunctions.mpr ⟨_,rfl⟩

theorem complete {f : ℂ → ℂ} (h : Quantized N f) : ∃ a : Slot N → ℂ, frame a = f := by
  obtain ⟨a,rfl⟩ := wavefunctions.mp h
  refine ⟨fun i => a i / factor i,?_⟩
  simp only [frame,div_mul_cancel₀ _ (factor_ne _)]

theorem inverse_left (N : ℕ) : inverse N * vandermonde (points N) = 1 := by
  apply nonsing_inv_mul
  rw [isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

theorem recover (a : Slot N → ℂ) : decode N (frame a) = a := by
  let b := fun j => a j * factor j
  have e (i : Slot N) : frame a (points N i) = (vandermonde (points N) *ᵥ b) i := by
    simp only [frame,express,mulVec,dotProduct,vandermonde_apply,b,mul_comm]
  funext j
  rw [decode]
  simp_rw [weights,e,div_mul_eq_mul_div,← Finset.sum_div]
  change (inverse N *ᵥ (vandermonde (points N) *ᵥ b)) j / _ = _
  rw [mulVec_mulVec,inverse_left,one_mulVec]
  exact mul_div_cancel_right₀ _ (factor_ne _)

theorem reconstruct {f : ℂ → ℂ} (h : Quantized N f) : frame (decode N f) = f := by
  obtain ⟨a,rfl⟩ := complete h
  rw [recover]

end
end Theory.Giant
