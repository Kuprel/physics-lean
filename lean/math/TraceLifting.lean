import math.MatrixConjugation
import math.FermionFactor
import math.RadialIsometry

/-!
# Exact diagonal reduction at finite rank

All conjugation invariant polynomials on one complex matrix are generated
by the first n traces. Diagonal restriction identifies this algebra with
the symmetric polynomials. Multiplication by the fermion ground state
then gives every alternating polynomial, with the Fock inner product
controlled by the radial isometry.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix CompletedFock
open scoped InnerProductSpace

variable {n : ℕ}

def generic (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (Entry n)) :=
  Matrix.of fun i j => X (i,j)

def powerTrace (n k : ℕ) : Poly (Entry n) := trace (generic n ^ k)

theorem read_powerTrace (k : ℕ) (A : Mat n) :
    read A (powerTrace n k) = trace (A^k) := by
  have e : (read A).mapMatrix (generic n) = A := by
    ext i j
    simp [RingHom.mapMatrix_apply, generic, read_X]
  rw [powerTrace, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, e]

theorem class_trace (n k : ℕ) : ClassFunction (powerTrace n k) := by
  intro A B C h d
  let u : (Mat n)ˣ := ⟨C,B,d,h⟩
  rw [read_powerTrace, read_powerTrace, show (C*A*B)^k = C*A^k*B from u.conj_pow A k,
    trace_mul_cycle, h, one_mul]

theorem restrict_trace (n k : ℕ) : restrict (powerTrace n k) = psum (Fin n) ℂ k := by
  apply MvPolynomial.funext
  intro x
  rw [restrict_eval, read_powerTrace, diagonal_pow, trace_diagonal, psum]
  simp

def traces (n : ℕ) : Subalgebra ℂ (Poly (Entry n)) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin n => powerTrace n (i.val+1)))

theorem class_of_mem {f : Poly (Entry n)} (hf : f ∈ traces n) : ClassFunction f := by
  unfold traces at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact class_trace n _
  | algebraMap c => intro A B C _ _; exact (read_C _ c).trans (read_C _ c).symm
  | add f g _ _ a b => intro A B C l r; simp only [map_add, a A B C l r, b A B C l r]
  | mul f g _ _ a b => intro A B C l r; simp only [map_mul, a A B C l r, b A B C l r]

theorem power_sum_mem (k : ℕ) (h : k ≤ n) :
    psum (Fin n) ℂ k ∈ (traces n).map restrict := by
  cases k with
  | zero => rw [psum_zero]; exact Subalgebra.natCast_mem _ _
  | succ i =>
    exact Subalgebra.mem_map.mpr ⟨powerTrace n (i+1),
      Algebra.subset_adjoin (Set.mem_range.mpr ⟨⟨i,h⟩,rfl⟩), restrict_trace _ _⟩

theorem elementary_mem (k : ℕ) (h : k ≤ n) :
    esymm (Fin n) ℂ k ∈ (traces n).map restrict := by
  let S := (traces n).map restrict
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases z : k = 0
    · rw [z, esymm_zero]
      exact S.one_mem
    have e : (k : ℂ) • esymm (Fin n) ℂ k ∈ S := by
      rw [MvPolynomial.smul_eq_C_mul, map_natCast, mul_esymm_eq_sum]
      refine S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.sum_mem ?_)
      rintro ⟨i,j⟩ hij
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hij
      have t : i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp a
      change i < k at b
      exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
        (ih i b (by omega))) (power_sum_mem j (by omega))
    simpa only [inv_smul_smul₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr z)] using
      S.smul_mem e (k:ℂ)⁻¹

theorem lift_symmetric {q : Poly (Fin n)} (hq : q.IsSymmetric) :
    ∃ f ∈ traces n, restrict f = q := by
  apply Subalgebra.mem_map.mp
  obtain ⟨p,e⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨q,hq⟩
  have eq := congrArg Subtype.val e
  rw [esymmAlgHom_apply] at eq
  change _ = q at eq
  rw [← eq]
  clear e eq
  let S := (traces n).map restrict
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact S.algebraMap_mem _
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact S.mul_mem hf (elementary_mem _ i.isLt)

theorem sea_vector_ne (n : ℕ) : embed (sea n) ≠ 0 :=
  fun h => sea_ne n (CompletedFock.injective (h.trans (map_zero _).symm))

theorem restrict_injective {f g : Poly (Entry n)} (hf : Invariant f) (hg : Invariant g)
    (e : restrict f = restrict g) : f = g := by
  have h := radial_inner (hf.sub hg) (hf.sub hg)
  have z : radial (f-g) = 0 := by rw [radial, map_sub, e, sub_self, zero_mul]
  rw [z, map_zero, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero,
    inner_self_eq_zero] at h
  exact sub_eq_zero.mp (CompletedFock.injective
    ((h.resolve_right (sea_vector_ne n)).trans (map_zero _).symm))

theorem class_iff_mem {f : Poly (Entry n)} : ClassFunction f ↔ f ∈ traces n := by
  refine ⟨fun h => ?_, class_of_mem⟩
  obtain ⟨g,hg,e⟩ := lift_symmetric h.symmetric
  rwa [← restrict_injective (class_of_mem hg).invariant h.invariant e]

theorem class_iff_alternating {p : Poly (Fin n)} :
    Alternating p ↔ ∃! f, ClassFunction f ∧ radial f = p := by
  rw [factor_iff]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨f,hf,rfl⟩ := lift_symmetric hq
    refine ⟨f, ⟨class_of_mem hf, rfl⟩, fun g hg => ?_⟩
    exact restrict_injective hg.1.invariant (class_of_mem hf).invariant
      (mul_right_cancel₀ (sea_ne n) hg.2)
  · rintro ⟨f,⟨h,rfl⟩,_⟩
    exact ⟨restrict f,h.symmetric,rfl⟩

end
end Theory.MatrixOscillator
