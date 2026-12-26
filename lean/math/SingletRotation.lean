import math.TracelessSector
import math.FockMotion
import math.InvariantFlow

/-!
# Degree rotations and the filled-level energy offset

A common rotation of all coordinates acts diagonally on occupation
states. The fermion determinant contributes its own degree. Subtracting
this ground energy leaves the excitation phase of the matrix polynomial.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial QuantumField CompletedFock

variable {ι : Type} {n : ℕ}

def dilate (z : ℂ) : Poly ι →ₐ[ℂ] Poly ι := aeval (fun i => z • X i)

theorem dilate_X (z : ℂ) (i : ι) : dilate z (X i) = z • X i := by simp [dilate]

theorem dilate_homogeneous (z : ℂ) {k : ℕ} {f : Poly ι} (h : f.IsHomogeneous k) :
    dilate z f = z^k • f := by
  refine by_degree (P := fun k f => dilate z f = z^k • f) (fun _ => by simp)
    (fun _ => by simp [dilate]) ?_ ?_ h
  · intro k f g hf hg
    rw [map_add, hf, hg, smul_add]
  · intro k f i hf
    rw [map_mul, hf, dilate_X, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

theorem dilate_coeff (z : ℂ) (f : Poly ι) (s : ι →₀ ℕ) :
    (dilate z f).coeff s = z ^ s.degree * f.coeff s := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply, hf,
      hg, mul_add]
  | monomial m c =>
    rw [dilate_homogeneous z (isHomogeneous_monomial _ rfl), AddMonoidAlgebra.coeff_smul,
      smul_apply, smul_eq_mul]
    by_cases e : s = m <;> simp [coeff_monomial, e]

theorem dilate_read (z : ℂ) (A : Mat n) (f : Poly (Entry n)) :
    read A (dilate z f) = read (z • A) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dilate, read_C]
  | add f g hf hg => simp [hf,hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, h, dilate_X, MvPolynomial.smul_eq_C_mul, map_mul,
      read_C, read_X, read_X, Matrix.smul_apply, smul_eq_mul]

theorem dilate_mem (z : ℂ) {f : Poly (Entry n)} (h : f ∈ singlets n) :
    dilate z f ∈ singlets n := by
  constructor
  · intro A B C l r
    rw [dilate_read, dilate_read, ← h.1 (z • A) B C l r, Matrix.mul_smul, Matrix.smul_mul]
  · intro c
    apply read_ext
    intro A
    rw [read_translate, dilate_read, dilate_read, smul_add, smul_smul, ← read_translate, h.2]

theorem restrict_dilate (z : ℂ) (f : Poly (Entry n)) :
    restrict (dilate z f) = dilate z (restrict f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dilate, restrict]
  | add f g hf hg => simp [hf,hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, map_mul, h, dilate_X, map_smul, restrict_X]
    by_cases e : i = j <;> simp [e, dilate_X]

theorem radial_dilate (z : ℂ) (f : Poly (Entry n)) :
    dilate z (radial f) = z ^ ground n • radial (dilate z f) := by
  rw [radial, radial, map_mul, restrict_dilate, dilate_homogeneous z (sea_homogeneous n),
    mul_smul_comm]

theorem phase_pow (t : ℝ) (k : ℕ) : (phase (-t))^k = phase (-t * k) := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, phase_add]

def spectrum (ι : Type) (offset : ℝ) (s : ι →₀ ℕ) := (s.degree : ℝ) - offset

def evolution (ι : Type) (offset : ℝ) : Stone.Flow (Hilbert ι) where
  U := FockMotion.flow (spectrum ι offset)
  zero := FockMotion.zero_time _
  add := FockMotion.add_time _
  strong := FockMotion.strong_continuity _

theorem evolution_embed [Fintype ι] (offset t : ℝ) (f : Poly ι) :
    (evolution ι offset).U t (embed f) =
      phase (t * offset) • embed (dilate (phase (-t)) f) := by
  apply lp.ext
  funext s
  change phase (t * (-((s.degree:ℝ) - offset))) * embed f s =
    phase (t * offset) * embed (dilate (phase (-t)) f) s
  rw [show t * (-((s.degree:ℝ) - offset)) = t * offset + -t * s.degree by ring, phase_add,
    amplitude, amplitude, dilate_coeff, phase_pow]
  ring

theorem evolution_matrix (t : ℝ) (f : Poly (Entry n)) :
    (evolution (Entry n) 0).U t (embed f) = embed (dilate (phase (-t)) f) := by
  rw [evolution_embed, mul_zero, show phase 0 = 1 by simp [phase], one_smul]

theorem evolution_radial (t : ℝ) (f : Poly (Entry n)) :
    (evolution (Fin n) (ground n)).U t (embed (radial f)) =
      embed (radial (dilate (phase (-t)) f)) := by
  rw [evolution_embed, radial_dilate, map_smul, smul_smul, phase_pow, ← phase_add,
    neg_mul, add_neg_cancel, show phase 0 = 1 by simp [phase], one_smul]

end
end Theory.MatrixOscillator
