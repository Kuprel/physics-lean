import FromAxioms.SpinSignal
import FromAxioms.InteractionGraph

/-!
# Exponential clustering for a gapped finite interaction graph

Use an energy basis with the unique ground vector first and shift its
energy to zero. The network labels include the first probe and the
skew-adjoint interaction generators. The distance to the second probe
is measured in units of interaction range. For a chain of increasing
length, fixed strength, degree, gap and probe norms give a common
exponential estimate. No factor depends on the dimension of the matrix.
-/
namespace FromAxioms.SpinSpectral
open Matrix LocalCommutator GaussianGap Real
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem clustering (ω : ι → ℝ) (N : Network (Op ι) κ) (hgen : N.H = generator ω)
    (i : κ) (B : Op ι) (ha : (N.A i).IsHermitian) (hb : B.IsHermitian)
    (d : κ → ℝ) (hi : 0 < d i) (init : ∀ j, 0 < d j → Commute (N.A j) B)
    {J v γ : ℝ} {Z : ℕ} (hj : 0 ≤ J) (bound : ∀ j, ‖N.A j‖ ≤ J)
    (degree : ∀ j, (N.nbr j).card ≤ Z)
    (range : ∀ j, ∀ k ∈ N.nbr j, d j - d k ≤ 1)
    (hv : 0 < v) (speed : 2*J*((Z:ℝ)*exp 1) ≤ v)
    (hg : 0 < γ) (gap : ∀ j, γ ≤ ω j) :
    π * |connected (N.A i) B| ≤
      2*(J*‖B‖) * exp (-(d i)/4) * √(π/(1/2)) +
      (J*‖B‖) * (√π * (exp (-((γ/v)^2)*d i/8) * √(π/(1/8)))) := by
  have h (t : ℝ) : |signal (N.A i) B ω t| ≤
      2*(J*‖B‖) * (v*|t|) * exp (v*|t|-d i) := by
    have e := N.cone (flow ω B) d hj bound degree range speed
      (by rw [hgen]; exact evolution ω B) (by rw [at_zero]; exact init) i hi t
    rw [at_zero,mul_assoc 2 J] at e
    exact (signal_le _ _ _ _).trans e
  have e := GaussianGap.cluster (coeff (N.A i) B) (fun j => ω j/v) hi.le
    (show 0 ≤ J*‖B‖ by positivity) (div_pos hg hv)
    (fun j => div_le_div_of_nonneg_right (gap j) hv.le) (scale ha hb ω hv h)
  rw [correlation]
  have hm := (variation ha B).trans (mul_le_mul_of_nonneg_right (bound i) (norm_nonneg B))
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity)))
end
end FromAxioms.SpinSpectral
