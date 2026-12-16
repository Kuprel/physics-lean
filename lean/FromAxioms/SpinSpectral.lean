import FromAxioms.LocalCommutator

/-!
# Ground and excited spectral overlaps in an energy basis

The distinguished level none is the unique ground vector. All other
levels are labeled by ι, with their energies measured above the ground
energy. The Hamiltonian generator includes i. The Heisenberg flow is
verified entry by entry in the operator norm.
-/
namespace FromAxioms.SpinSpectral
open Matrix LocalCommutator
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
abbrev Op (ι : Type*) := Matrix (Option ι) (Option ι) ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (ω : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => ω i
def generator (ω : ι → ℝ) : Op ι := diagonal fun i => (energy ω i : ℂ)*Complex.I
def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def flow (ω : ι → ℝ) (B : Op ι) (t : ℝ) : Op ι :=
  Matrix.of fun i j => phase ((energy ω i - energy ω j)*t) * B i j

omit [Fintype ι] [DecidableEq ι] in
theorem at_zero (ω : ι → ℝ) (B : Op ι) : flow ω B 0 = B := by
  ext
  simp [flow,phase]

theorem entry_diff {U : ℝ → Op ι} {V : Op ι} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => U s i j) (V i j) t) : HasDerivAt U V t := by
  have hi : HasDerivAt (fun s => ∑ i, ∑ j, U s i j • Matrix.single i j (1:ℂ))
      (∑ i, ∑ j, V i j • Matrix.single i j (1:ℂ)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).smul_const _
  have e (A : Op ι) : (∑ i, ∑ j, A i j • Matrix.single i j (1:ℂ)) = A := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single A]
    simp [Matrix.smul_single]
  simp only [e] at hi
  exact hi

theorem evolution (ω : ι → ℝ) (B : Op ι) (t : ℝ) :
    HasDerivAt (flow ω B) (comm (generator ω) (flow ω B t)) t := by
  apply entry_diff
  intro i j
  have h := (((((hasDerivAt_id' t).const_mul (energy ω i - energy ω j)).ofReal_comp).mul_const
    Complex.I).cexp).mul_const (B i j)
  simp only [flow,phase,Matrix.of_apply,LocalCommutator.comm,generator,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  convert! h using 1
  push_cast
  ring

theorem column (A : Op ι) : (∑ j, ‖A j none‖^2) ≤ ‖A‖^2 := by
  have e := A.l2_opNorm_mulVec (EuclideanSpace.single none 1)
  rw [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] at e
  have eq : (EuclideanSpace.single (ι:=Option ι) none (1:ℂ)).ofLp = Pi.single none 1 := rfl
  rw [eq, Matrix.mulVec_single_one] at e
  have he := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [EuclideanSpace.norm_sq_eq] at he
  exact he

theorem entry (A : Op ι) : ‖A none none‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (Finset.single_le_sum (f:=fun i => ‖A i none‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ none)).trans (column A)

def coeff (A B : Op ι) (i : ι) := (A none (some i) * B (some i) none).re
def connected (A B : Op ι) := ((A*B) none none - A none none*B none none).re

omit [DecidableEq ι] in
theorem correlation (A B : Op ι) : connected A B = ∑ i, coeff A B i := by
  simp only [connected,Matrix.mul_apply,Fintype.sum_option,add_sub_cancel_left,Complex.re_sum,coeff]

theorem variation {A : Op ι} (ha : A.IsHermitian) (B : Op ι) :
    (∑ i, |coeff A B i|) ≤ ‖A‖ * ‖B‖ := by
  have h (C : Op ι) : (∑ i, ‖C (some i) none‖^2) ≤ ‖C‖^2 := by
    have e := column C
    rw [Fintype.sum_option] at e
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e
  refine (Finset.sum_le_sum (g:=fun i => ‖A (some i) none‖ * ‖B (some i) none‖)
    (fun i _ => ?_)).trans ?_
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,← ha.apply none (some i),norm_star]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (h A) (h B) (by positivity) (sq_nonneg _))
end
end FromAxioms.SpinSpectral
