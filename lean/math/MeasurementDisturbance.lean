import math.PureLuders
import math.PureHelstrom
import math.PureDephasing

/-!
# Conditional states and perfectly distinguishable supports

Relate the subnormalized branches to the actual normalized state given
a positive outcome. Express vanishing binary error directly in terms of
the two support projections. The pure-record result uses the same
positive spectral tests.
-/
namespace Theory
open Matrix Measurement QuantumChannels SpectralTests
open scoped ComplexOrder
noncomputable section

namespace SharpInstrument
variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]
  {P : I → Matrix N N ℂ} {L : I → J → Matrix N N ℂ}

omit [Fintype I] [DecidableEq N] in
theorem branch_trace (hl : Sharp P L) (i : I) (ρ : Matrix N N ℂ) :
    (evolve (L i) ρ).trace = (ρ * P i).trace := by
  classical
  have h := pairing (L i) ρ 1
  simpa only [Matrix.mul_one,pull,hl i] using h

/-- The conditional state is normalized, lies in the observed subspace
and equals the Lüders state under nondisturbance. -/
theorem conditional_state (h : Projective P) (hl : Sharp P L) (hr : Repeatable P L)
    (i : I) {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef)
    (hw : 0 < (ρ * P i).trace.re) :
    let w := (ρ * P i).trace.re
    let T := w⁻¹ • evolve (L i) ρ
    T.PosSemidef ∧ T.trace = 1 ∧ P i * T * P i = T ∧
      (Undisturbed P L → T = w⁻¹ • (P i * ρ * P i)) := by
  intro w T
  have left : P i * T = T := by
    unfold T
    rw [Matrix.mul_smul,output_support h hl hr]
  have ht : T.PosSemidef := (evolve_pos _ hp).smul (inv_nonneg.mpr hw.le)
  have right : T * P i = T := by
    simpa only [conjTranspose_mul,(h.hermitian i).eq,ht.isHermitian.eq] using
      congrArg conjTranspose left
  refine ⟨ht,?_,by rw [left,right],fun hn => ?_⟩
  · have z : (ρ * P i).trace = (w : ℂ) := by
      have hr' := (evolve_pos (L i) hp).isHermitian
      have e := congrArg Matrix.trace hr'.eq
      rw [trace_conjTranspose,branch_trace hl i] at e
      exact (Complex.conj_eq_iff_re.mp e).symm
    unfold T
    rw [trace_smul,branch_trace hl i,z,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne')]
  · unfold T
    rw [luders h hl hn i hp]

end SharpInstrument

namespace Helstrom
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ} {p q : ℝ}

theorem orthogonal_supports (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ρ * σ = 0 ↔ positiveTest hρ.isHermitian * positiveTest hσ.isHermitian = 0 := by
  have right (T : Matrix n n ℂ) (ht : T.PosSemidef) :
      T * positiveTest ht.isHermitian = T := by
    simpa only [conjTranspose_mul,ht.isHermitian.eq,(is_test ht.isHermitian).1.isHermitian.eq]
      using congrArg conjTranspose (support_mul ht)
  constructor
  · intro hz
    have a : σ * spec hσ.isHermitian (fun x => x⁻¹) = positiveTest hσ.isHermitian := by
      simpa only [conjTranspose_mul,hσ.isHermitian.eq,spec_hermitian,
        (is_test hσ.isHermitian).1.isHermitian.eq] using
        congrArg conjTranspose (support_factor hσ)
    rw [← support_factor hρ,← a,Matrix.mul_assoc,← Matrix.mul_assoc ρ,hz,
      Matrix.zero_mul,Matrix.mul_zero]
  · intro hz
    calc
      _ = (ρ * positiveTest hρ.isHermitian) * (positiveTest hσ.isHermitian * σ) := by
        rw [right ρ hρ,support_mul hσ]
      _ = 0 := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (positiveTest _),hz,
        Matrix.zero_mul,Matrix.mul_zero]

theorem perfect_iff_orthogonal (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    let h := (hρ.smul hp.le).isHermitian.sub (hσ.smul hq.le).isHermitian
    (1 - traceNorm h) / 2 = 0 ↔ positiveTest hρ.isHermitian * positiveTest hσ.isHermitian = 0 :=
  (formula_zero_iff hρ hσ ha hb hp hq hs).trans (orthogonal_supports hρ hσ)

end Helstrom
end
end Theory
