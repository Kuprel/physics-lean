import math.CoordinateTaylor
import math.SeaProfile

/-!
# A local probe built from matrix operations

All inputs to the finite recursion are matrix traces, the opposite-index
matrix Laplacian and scalars. The separate radial calculation identifies
the result with the sum of lifted coordinate evaluations. The two cutoffs
correspond to the bra and ket degrees.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open FockSlice MvPolynomial Finset
open scoped ComplexConjugate

variable {n : ℕ} {f : Poly (Entry n)}

def shiftedJet (n : ℕ) (z : ℂ) : ℕ → ℕ → ℕ → Poly (Entry n) → Poly (Entry n)
  | 0, a, b, g => matrixJet n a b g
  | m+1, a, b, g => z • shiftedJet n z m a b g - shiftedJet n z m (a+1) b g

theorem shifted_radial (hf : Invariant f) (z : ℂ) (m a b : ℕ) :
    Invariant (shiftedJet n z m a b f) ∧
    radial (shiftedJet n z m a b f) =
      ∑ i, X i^a * ((C z-X i)^m * jets i b (radial f)) := by
  induction m generalizing a with
  | zero =>
    simpa only [shiftedJet, pow_zero, one_mul, normal] using jet_radial hf a b
  | succ m ih =>
    obtain ⟨h,e⟩ := ih a
    obtain ⟨k,g⟩ := ih (a+1)
    rw [shiftedJet]
    refine ⟨(h.smul z).sub k, ?_⟩
    rw [radial_sub, radial_smul, e, g, Finset.smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    ring

theorem invariant_sum {ι : Type} (s : Finset ι) (p : ι → Poly (Entry n))
    (h : ∀ i ∈ s, Invariant (p i)) : Invariant (∑ i ∈ s, p i) := by
  intro a b
  rw [map_sum]
  exact sum_eq_zero fun i hi => h i hi a b

theorem radial_sum {ι : Type} (s : Finset ι) (p : ι → Poly (Entry n)) :
    radial (∑ i ∈ s, p i) = ∑ i ∈ s, radial (p i) := by
  simp only [radial, map_sum, sum_mul]

def matrixProbe (z : ℂ) (d e : ℕ) (g : Poly (Entry n)) : Poly (Entry n) :=
  ∑ a ∈ range (d+1), (conj z^a / a.factorial) •
    ∑ b ∈ range (e+1), ((b.factorial : ℂ)⁻¹) • shiftedJet n z b a b g

theorem probe_invariant (hf : Invariant f) (z : ℂ) (d e : ℕ) :
    Invariant (matrixProbe z d e f) := by
  apply invariant_sum
  intro a _
  exact (invariant_sum _ _ fun b _ => ((shifted_radial hf z b a b).1.smul _)).smul _

/-- Only the degree of the matrix input and the rank enter the cutoff. -/
def probeDegree (f : Poly (Entry n)) := f.totalDegree + (n-1)

theorem restrict_degree (f : Poly (Entry n)) : (restrict f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  exact (restrict_homogeneous (homogeneousComponent_isHomogeneous _ _)).totalDegree_le.trans
    (Nat.le_of_lt_succ (mem_range.mp hk))

theorem radial_degree (f : Poly (Entry n)) (i : Fin n) :
    (radial f).degreeOf i ≤ probeDegree f := by
  rw [radial, probeDegree]
  exact (degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add ((degreeOf_le_totalDegree _ _).trans (restrict_degree f)) (degree_sea i))

theorem probe_radial (hf : Invariant f) (z : ℂ) (d : ℕ) {e : ℕ} (he : probeDegree f ≤ e) :
    radial (matrixProbe z d e f) = ∑ i, component i z d (radial f) := by
  have h (a : ℕ) : radial (∑ b ∈ range (e+1),
      ((b.factorial:ℂ)⁻¹) • shiftedJet n z b a b f) =
      ∑ i, X i^a * slice i z (radial f) := by
    simp only [radial_sum, radial_smul, (shifted_radial hf z _ _ _).2, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← taylor_slice i z ((radial_degree f i).trans he), taylor]
    simp only [mul_sum, mul_smul_comm]
  rw [matrixProbe, radial_sum]
  simp only [radial_smul, h]
  simp only [smul_sum]
  rw [sum_comm]
  simp only [component, coherent, sum_mul, smul_mul_assoc]

end
end Theory.MatrixOscillator
