import math.FinitePinsker
import math.TraceDistance
import math.PureSpectral
import math.QuantumChannels

/-!
# Trace distance from quantum relative entropy

Read in a basis diagonalizing the difference, apply data processing,
and use the classical inequality on the resulting distributions. The
extended formulation includes singular states with different supports.
-/
namespace Theory.QuantumPinsker
noncomputable section
open Matrix Real TraceDistance QuantumChannels RelativeEntropy StrongSubadditivity
open scoped ComplexOrder

variable {N : Type*} [Fintype N] [DecidableEq N] {ρ σ : Matrix N N ℂ}

def scan (U : Matrix.unitaryGroup N ℂ) (i : N) :=
  single i i 1 * (U : Matrix N N ℂ)ᴴ

theorem complete (U : Matrix.unitaryGroup N ℂ) : ∑ i, (scan U i)ᴴ * scan U i = 1 := by
  simp only [scan,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_single,
    star_one,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (single _ _ _), single_mul_single_same, one_mul]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,sum_single_one,Matrix.one_mul]
  exact Unitary.coe_mul_star_self U

theorem scan_eq (U : Matrix.unitaryGroup N ℂ) (hp : ρ.PosSemidef) :
    evolve (scan U) ρ = diagR (readIn U ρ) := by
  let T := (U : Matrix N N ℂ)ᴴ * ρ * U
  have hs (i : N) : scan U i * ρ * (scan U i)ᴴ = single i i 1 * T * single i i 1 := by
    simp [T,scan,Matrix.mul_assoc]
  have he (i : N) : (readIn U ρ i : ℂ) = T i i := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp
        ((hp.conjTranspose_mul_mul_same (U : Matrix N N ℂ)).diag_nonneg (i := i))).2
  ext i j
  simp only [evolve,hs,Matrix.sum_apply,diagR,diagonal_apply,he]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      rw [mul_single_apply_same,single_mul_apply_same,ite_eq_left rfl,one_mul,mul_one]
    · simp [Matrix.mul_apply,single_apply,h]
  · intro k _ hk
    simp [Matrix.mul_apply,single_apply,hk]
  · simp

theorem diagonal_bound {p q : N → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (tp : ∑ i, p i = 1) (tq : ∑ i, q i = 1) :
    ↑(2 * ClassicalContinuity.variation p q ^ 2 : ℝ) ≤ relativeEntropy (diagR p) (diagR q) := by
  by_cases h : Supported (diagR p) (diagR q)
  · have ac (i : N) (hi : 0 < p i) : 0 < q i := by
      by_contra! hq'
      have e := (supported_iff_kernel (real_diagonal_pos hp)
        (real_diagonal_pos hq)).mp h (Pi.single i 1) (by
          simp [hq'.antisymm (hq i)])
      have a := congrFun e i
      simp at a
      exact hi.ne' a
    rw [of_support h,EReal.coe_le_coe_iff,PureSpectral.on_diagonal,PureSpectral.on_diagonal]
    refine (FinitePinsker.pinsker hp hq tp tq ac).trans_eq ?_
    simp [diagR,diagonal_sub,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  rw [top_iff.mpr h]
  exact le_top

theorem pinsker (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    (tp : ρ.trace = 1) (tq : σ.trace = 1) :
    ↑(2 * distance hp hq ^ 2 : ℝ) ≤ relativeEntropy ρ σ := by
  obtain ⟨U,h⟩ := attained hp hq tp tq
  refine le_trans ?_ (kraus_data_processing (complete U) hp hq)
  rw [scan_eq U hp,scan_eq U hq,← h]
  exact diagonal_bound (read_nonneg hp U) (read_nonneg hq U)
    (by rw [read_sum,tp,Complex.one_re]) (by rw [read_sum,tq,Complex.one_re])

end
end Theory.QuantumPinsker
