import math.ChiralIntegrals

/-!
# Normalizing the light scalar in the linearized action

The two physical inputs are the overall coupling at unit radius
and the quadratic coefficient per unit harmonic norm, equations
(3.16) and (3.23) of https://arxiv.org/abs/hep-th/9806074. The
sphere norm is already integrated in overlap. Each unit three-sphere
has volume (2π)²/2 and the remaining circle has length 2π.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Real

def gravity (N : ℕ) := 4*(N:ℝ)^2 / (2*π)^5
def kinetic (p : ℝ) := 32*p*(p-1)*(p+2)/(p+1)
def angles := ((2*π)^2/2)^2 * (2*π)

def pairing (N i j : ℕ) :=
  (gravity N * angles * kinetic (↑(j+2:ℕ)):ℝ) *
    overlap (scalar (primary i)) (scalar (primary j))

def weight (N k : ℕ) : ℝ := 16*(N:ℝ)^2*k / ((k:ℝ)+1)^2
def scale (N k : ℕ) : ℝ := ((k:ℝ)+1)/(4*N*Real.sqrt k)

theorem constant (N : ℕ) : gravity N * angles = (N:ℝ)^2 := by
  unfold gravity angles
  have := Real.pi_ne_zero
  field_simp
  ring

theorem nonzero_add (j r : ℕ) (h : 0 < r) : (j:ℂ)+r ≠ 0 := by
  exact_mod_cast (Nat.add_pos_right j h).ne'

theorem mode_norm (N j : ℕ) : pairing N j j = (weight N (j+2):ℂ) := by
  rw [pairing,constant,intensity,kinetic,weight]
  push_cast
  have a : (j:ℂ)+1 ≠ 0 := by simpa using nonzero_add j 1 (by decide)
  have b : (j:ℂ)+3 ≠ 0 := by simpa using nonzero_add j 3 (by decide)
  have c : (j:ℂ)+4 ≠ 0 := by simpa using nonzero_add j 4 (by decide)
  rw [show (j:ℂ)+2-1 = j+1 by ring,show (j:ℂ)+2+1 = j+3 by ring,show (j:ℂ)+2+2 = j+4 by ring]
  field_simp
  ring

theorem gram (N i j : ℕ) : pairing N i j = if i = j then (weight N (j+2):ℂ) else 0 := by
  split
  · subst i; exact mode_norm _ _
  · rename_i h
    rw [pairing,orthogonal_waves h,mul_zero]

variable {N k : ℕ}

theorem scale_sq (N k : ℕ) : scale N k ^ 2 = ((k:ℝ)+1)^2 / (16*(N:ℝ)^2*k) := by
  rw [scale,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
  norm_num

theorem scale_normalizes (hN : 0 < N) (hk : 0 < k) : scale N k ^ 2 * weight N k = 1 := by
  rw [scale_sq,weight]
  field_simp

theorem orthonormal (hN : 0 < N) (i j : ℕ) :
    (scale N (i+2):ℂ) * (scale N (j+2):ℂ) * pairing N i j = if i = j then 1 else 0 := by
  rw [gram]
  split
  · subst i
    rw [← sq,← Complex.ofReal_pow,← Complex.ofReal_mul,scale_normalizes hN (by omega),
      Complex.ofReal_one]
  · rw [mul_zero]

end
end Theory.KaluzaKlein
