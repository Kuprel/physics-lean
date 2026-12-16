import FromAxioms.SpinSpectral
import FromAxioms.GapClustering

/-!
# The odd part of a ground-state commutator

Taking the difference at opposite times removes the cosine term even
when the spectral overlaps are complex. The remaining coefficients
sum to the real connected correlation of the two observables.
-/
namespace FromAxioms.SpinSpectral
open Matrix LocalCommutator GaussianGap
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem odd_scalar (a b : ℂ) (x : ℝ) :
    (a * (phase x * b) - (phase (-x) * conj b) * conj a).im -
    (a * (phase (-x) * b) - (phase x * conj b) * conj a).im =
    4 * ((a*b).re * Real.sin x) := by
  simp only [phase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.mul_re,
    Complex.mul_im,Complex.sub_im,Complex.conj_im,Complex.conj_re,Real.sin_neg,Real.cos_neg]
  ring

def signal (A B : Op ι) (ω : ι → ℝ) (t : ℝ) :=
  (LocalCommutator.comm A (flow ω B t) none none).im

theorem signal_sum (A B : Op ι) (ω : ι → ℝ) (t : ℝ) :
    signal A B ω t = ∑ i, (A none (some i) * (phase (ω i*t) * B (some i) none) -
    (phase (-(ω i*t)) * B none (some i)) * A (some i) none).im := by
  rw [signal,← Complex.im_sum]
  congr 1
  simp only [LocalCommutator.comm,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_option,flow,
    Matrix.of_apply,energy,zero_sub,sub_zero,neg_mul,Finset.sum_sub_distrib]
  ring

theorem signal_odd {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (ω : ι → ℝ) (t : ℝ) :
    signal A B ω t - signal A B ω (-t) = 4 * oddPart (coeff A B) ω t := by
  rw [signal_sum,signal_sum,← Finset.sum_sub_distrib,oddPart,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : A (some i) none = conj (A none (some i)) := (ha.apply _ _).symm
  have f : B none (some i) = conj (B (some i) none) := (hb.apply _ _).symm
  rw [e,f,mul_neg,neg_neg]
  exact odd_scalar _ _ _

theorem signal_le (A B : Op ι) (ω : ι → ℝ) (t : ℝ) :
    |signal A B ω t| ≤ ‖LocalCommutator.comm A (flow ω B t)‖ :=
  (Complex.abs_im_le_norm _).trans (entry _)

theorem scale {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (ω : ι → ℝ)
    {M d v : ℝ} (hv : 0 < v)
    (h : ∀ t, |signal A B ω t| ≤ 2*M * (v*|t|) * Real.exp (v*|t|-d)) (t : ℝ) :
    |oddPart (coeff A B) (fun i => ω i/v) t| ≤ M*|t| * Real.exp (|t|-d) := by
  have e : oddPart (coeff A B) (fun i => ω i/v) t = oddPart (coeff A B) ω (t/v) := by
    unfold oddPart
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div,mul_div_assoc]
  rw [e]
  have q := (abs_sub _ _).trans (add_le_add (h (t/v)) (h (-(t/v))))
  rw [signal_odd ha hb,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_neg,
    abs_div,abs_of_pos hv,mul_div_cancel₀ _ hv.ne'] at q
  linarith
end
end FromAxioms.SpinSpectral
