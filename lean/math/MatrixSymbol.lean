import math.MatrixCompression
import math.HusimiBulk

/-!
# The full fermion-plane symbol from traceless matrix measurements

The matrix definition uses its own trace recursion and its own
factorial inner product. Matching all moments is unnecessary. We
prove equality at each point, with independent bra and ket cutoffs.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock FockSlice MvPolynomial
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem radial_normalized {f g : Poly (Entry n)} (hf : Invariant f) (hg : Invariant g) :
    ⟪embed f, embed g⟫_ℂ =
      ⟪unitFactor n • embed (radial f), unitFactor n • embed (radial g)⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, radial_inner hf hg, inner_self_eq_norm_sq_to_K,
    unitFactor, Complex.conj_ofReal, Complex.ofReal_inv]
  have h := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sea_vector_ne n))
  field_simp
  rfl

theorem right_component (i : Fin n) (z : ℂ) {d : ℕ} (p q : Poly (Fin n))
    (h : p.degreeOf i ≤ d) :
    ⟪embed p, embed (component i z d q)⟫_ℂ =
      ⟪embed (slice i z p), embed (slice i z q)⟫_ℂ := by
  rw [← inner_conj_symm, reproduce _ _ _ _ _ h, inner_conj_symm]

variable [NeZero n]

def matrixSymbol (p q : singlets n) (z : ℂ) : ℂ :=
  ⟪matrixVector n p, matrixVector n
    (compressed z (probeDegree p.val) (probeDegree q.val) q)⟫_ℂ * PlaneGaussian.gaussian z

def particleSymbol (p q : relative n) := Husimi.symbol (orbital p) (orbital q)

theorem cutoff_symbol (p q : singlets n) (z : ℂ) {d e : ℕ}
    (hd : probeDegree p.val ≤ d) (he : probeDegree q.val ≤ e) :
    ⟪matrixVector n p, matrixVector n (compressed z d e q)⟫_ℂ * PlaneGaussian.gaussian z =
      particleSymbol (correspondence n p) (correspondence n q) z := by
  have hf := singlet_invariant p.property
  have hg := singlet_invariant q.property
  rw [compressed_pair, radial_normalized hf (probe_invariant hg _ _ _), probe_radial hg z d he]
  change _ = Husimi.symbol (unitFactor n • radial p.val) (unitFactor n • radial q.val) z
  simp only [Husimi.symbol, atPoint, map_smul, map_sum, Finset.smul_sum, inner_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    right_component i z _ _ ((radial_degree _ _).trans hd)]

theorem symbol_match (p q : singlets n) (z : ℂ) :
    matrixSymbol p q z = particleSymbol (correspondence n p) (correspondence n q) z :=
  cutoff_symbol _ _ _ le_rfl le_rfl

theorem word_density (l r : List (Letter n)) (z : ℂ) :
    matrixSymbol ⟨matrixWord l,matrixWord_mem l⟩ ⟨matrixWord r,matrixWord_mem r⟩ z =
      transition l r z := by
  rw [symbol_match]
  have e (w : List (Letter n)) :
      correspondence n ⟨matrixWord w,matrixWord_mem w⟩ = ⟨particleWord w,particleWord_mem w⟩ :=
    Subtype.ext (word_radial w)
  rw [e, e]
  rfl

theorem matrix_vacuum_density (z : ℂ) :
    matrixSymbol (1 : singlets n) 1 z = (vacuumProfile n z : ℂ) := by
  rw [symbol_match, particleSymbol, Husimi.self]
  have h : correspondence n 1 = ⟨sea n,sea_mem n⟩ :=
    Subtype.ext (show radial (1 : Poly (Entry n)) = sea n by simp [radial])
  rw [h]
  rfl

end
end Theory.MatrixOscillator
