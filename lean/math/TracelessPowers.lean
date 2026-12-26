import math.TracelessSector

/-!
# The traceless matrix and its trace generators

Centering a matrix by its own mean trace implements the projection to
traceless matrices. Under restriction the trace powers become the
power sums about the mean particle position. Degrees 2 through n
generate the entire singlet algebra.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix

variable {n : ℕ}

/-- Remove the common scalar from a numerical matrix. -/
def remove (A : Mat n) : Mat n := A - ((n:ℂ)⁻¹ * A.trace) • 1

def center (n : ℕ) : Poly (Entry n) →ₐ[ℂ] Poly (Entry n) :=
  aeval (fun a => X a - if a.1 = a.2 then C ((n:ℂ)⁻¹) * powerTrace n 1 else 0)

def matrixPower (n k : ℕ) := center n (powerTrace n k)

def mean (n : ℕ) : Poly (Fin n) := C ((n:ℂ)⁻¹) * ∑ i : Fin n, X i

def particlePower (n k : ℕ) : Poly (Fin n) := ∑ i : Fin n, (X i - mean n)^k

theorem read_center (A : Mat n) (f : Poly (Entry n)) :
    read A (center n f) = read (remove A) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [center, read_C]
  | add f g hf hg => simp [hf,hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, h, read_X, center, aeval_X]
    simp only [remove, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, map_sub, read_X]
    by_cases e : i = j <;> simp [e, read_C, read_powerTrace]

theorem projection {f : Poly (Entry n)} (h : f ∈ singlets n) : center n f = f := by
  apply read_ext
  intro A
  rw [read_center, remove, sub_eq_add_neg, ← neg_smul, ← read_translate, h.2]

theorem class_center {f : Poly (Entry n)} (h : ClassFunction f) : ClassFunction (center n f) := by
  intro A B D l r
  rw [read_center, read_center, ← h (remove A) B D l r, remove, remove, trace_mul_cycle, l,
    Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, r]

theorem restrict_power (n k : ℕ) : restrict (matrixPower n k) = particlePower n k := by
  let P := (restrict (n := n)).comp (center n)
  have e : P.mapMatrix (generic n) = diagonal (fun i => X i - mean n) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, generic, Matrix.of_apply,
      P, AlgHom.comp_apply, center, aeval_X, diagonal_apply]
    rw [map_sub, restrict_X]
    by_cases d : i = j
    · rw [ite_eq_left d, ite_eq_left d, ite_eq_left d, map_mul, restrict_trace, psum_one]
      simp [mean, restrict]
    · simp [d]
  change P (trace (generic n ^ k)) = _
  rw [AddMonoidHom.map_trace, ← AlgHom.mapMatrix_apply, map_pow, e, diagonal_pow, trace_diagonal]
  rfl

theorem trace_homogeneous (n k : ℕ) : (powerTrace n k).IsHomogeneous k := by
  have h (l : ℕ) (i j : Fin n) : ((generic n ^ l) i j).IsHomogeneous l := by
    induction l generalizing i j with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero (Entry n) ℂ _
    | succ l ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact IsHomogeneous.sum _ _ _ fun a _ => (ih i a).mul (isHomogeneous_X ℂ (a,j))
  exact IsHomogeneous.sum _ _ _ fun i _ => h k i i

theorem matrix_homogeneous (n k : ℕ) : (matrixPower n k).IsHomogeneous k := by
  have h (a : Entry n) : (X a -
      if a.1 = a.2 then C ((n:ℂ)⁻¹) * powerTrace n 1 else 0).IsHomogeneous 1 := by
    apply (isHomogeneous_X ℂ a).sub
    split
    · exact (trace_homogeneous n 1).C_mul _
    · exact isHomogeneous_zero (Entry n) ℂ _
  simpa only [one_mul] using! (trace_homogeneous n k).aeval _ h

theorem particle_homogeneous (n k : ℕ) : (particlePower n k).IsHomogeneous k := by
  rw [← restrict_power]
  exact restrict_homogeneous (matrix_homogeneous n k)

variable [NeZero n]

theorem remove_trace (A : Mat n) : (remove A).trace = 0 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [remove, trace_smul, trace_one]
  field_simp
  ring

theorem remove_translate (A : Mat n) (c : ℂ) : remove (A + c • 1) = remove A := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (n:ℂ)⁻¹ * (A + c • (1 : Mat n)).trace = (n:ℂ)⁻¹ * A.trace + c := by
    simp [trace_smul, trace_one, mul_add]
    field_simp
  rw [remove, remove, e, add_smul]
  abel

theorem center_mem {f : Poly (Entry n)} (h : ClassFunction f) : center n f ∈ singlets n := by
  refine ⟨class_center h, fun c => ?_⟩
  apply read_ext
  intro A
  rw [read_translate, read_center, read_center, remove_translate]

theorem power_mem (k : ℕ) : matrixPower n k ∈ singlets n := center_mem (class_trace n k)

theorem trace_removed : matrixPower n 1 = 0 := by
  apply read_ext
  intro A
  rw [matrixPower, read_center, read_powerTrace, pow_one, remove_trace, map_zero]

def finiteTraces (n : ℕ) := Algebra.adjoin ℂ
  (Set.range (fun i : Fin (n-1) => matrixPower n (i.val+2)))

theorem generators_finite : singlets n = finiteTraces n := by
  apply le_antisymm
  · intro f hf
    have h (g : Poly (Entry n)) (hg : g ∈ traces n) : center n g ∈ finiteTraces n := by
      unfold traces at hg
      induction hg using Algebra.adjoin_induction with
      | mem g h =>
        obtain ⟨i,rfl⟩ := h
        rcases i with ⟨_|i,hi⟩
        · exact (show matrixPower n 1 ∈ finiteTraces n by rw [trace_removed]; exact zero_mem _)
        · exact Algebra.subset_adjoin (Set.mem_range.mpr ⟨⟨i,by omega⟩,rfl⟩)
      | algebraMap c => rw [AlgHom.commutes]; exact (finiteTraces n).algebraMap_mem c
      | add _ _ _ _ hf hg => rw [map_add]; exact add_mem hf hg
      | mul _ _ _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
    exact (projection hf) ▸ h f (class_iff_mem.mp hf.1)
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact power_mem _

end
end Theory.MatrixOscillator
