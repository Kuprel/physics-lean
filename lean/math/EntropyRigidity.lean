import math.QuantumPinsker
import math.PetzOptimizer

/-!
# Strong concavity of the von Neumann entropy

The midpoint entropy deficit in nats controls squared trace distance.
Equality forces identical states. No invertibility is needed.
-/
namespace Theory.TraceDistance
noncomputable section
open Matrix ClassicalContinuity
open scoped ComplexOrder

variable {N : Type*} [Fintype N] [DecidableEq N] {ρ σ τ : Matrix N N ℂ}

theorem triangle (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hr : τ.PosSemidef)
    (tp : ρ.trace = 1) (tq : σ.trace = 1) (tr : τ.trace = 1) :
    distance hp hq ≤ distance hp hr + distance hr hq := by
  obtain ⟨U,hU⟩ := attained hp hq tp tq
  rw [← hU]
  refine le_trans ?_ (add_le_add (variation_le hp hr tp tr U) (variation_le hr hq tr tq U))
  unfold variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => max_le ?_ (by positivity)
  exact (show readIn U ρ i - readIn U σ i = (readIn U ρ i - readIn U τ i) +
    (readIn U τ i - readIn U σ i) by ring).le.trans (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem zero_of_trace (hp : ρ.PosSemidef) (ht : ρ.trace = 0) : ρ = 0 := by
  simpa using Petz.vanish_of_trace hp (D := (1 : Matrix N N ℂ)) (by simp [ht])

theorem distance_zero (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (tp : ρ.trace = 1)
    (tq : σ.trace = 1) : distance hp hq = 0 ↔ ρ = σ := by
  constructor
  · intro h
    obtain ⟨P,N,hP,hN,e,t,s⟩ := jordan hp hq tp tq
    rw [h,Complex.ofReal_zero] at t s
    rw [zero_of_trace hP t,zero_of_trace hN s,sub_self] at e
    exact sub_eq_zero.mp e
  intro h
  subst σ
  obtain ⟨U,h⟩ := attained hp hp tp tp
  rw [← h]
  simp [variation]

end
end Theory.TraceDistance

namespace Theory.EntropyRigidity
noncomputable section
open Matrix TraceDistance RelativeEntropy Shannon Real
open scoped ComplexOrder

variable {N : Type*} [Fintype N] [DecidableEq N] {ρ σ : Matrix N N ℂ}

def half (ρ σ : Matrix N N ℂ) := (1/2 : ℝ) • (ρ + σ)

omit [DecidableEq N] [Fintype N] in
theorem half_pos (hp : ρ.PosSemidef) (hq : σ.PosSemidef) : (half ρ σ).PosSemidef :=
  (hp.add hq).smul (by norm_num : (0:ℝ) ≤ 1/2)

omit [DecidableEq N] in
theorem half_trace (tp : ρ.trace = 1) (tq : σ.trace = 1) : (half ρ σ).trace = 1 := by
  rw [half,trace_smul,trace_add,tp,tq,Complex.real_smul]
  norm_num

theorem half_support (hp : ρ.PosSemidef) (hq : σ.PosSemidef) : Supported ρ (half ρ σ) := by
  intro E he e
  rw [half,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,Complex.smul_re,
    Complex.add_re,smul_eq_mul] at e
  linarith only [e,(Capacity.trace_mul_posSemidef_nonneg _ _ hp he).1,
    (Capacity.trace_mul_posSemidef_nonneg _ _ hq he).1]

theorem midpoint (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (tp : ρ.trace = 1)
    (tq : σ.trace = 1) :
    (distance hp hq)^2 ≤ 2 * vonNeumann 1 (half ρ σ) - vonNeumann 1 ρ - vonNeumann 1 σ := by
  have hm := half_pos hp hq
  have tm := half_trace tp tq
  have a := QuantumPinsker.pinsker hp hm tp tm
  have b := QuantumPinsker.pinsker hq hm tq tm
  have hs : Supported σ (half ρ σ) := by
    rw [half,add_comm]
    exact half_support hq hp
  rw [of_support (half_support hp hq),EReal.coe_le_coe_iff,
    Matrix.mul_sub,trace_sub,Complex.sub_re] at a
  rw [of_support hs,EReal.coe_le_coe_iff, Matrix.mul_sub,trace_sub,Complex.sub_re] at b
  have h := triangle hp hq hm tp tq tm
  rw [distance_comm hm hq tm tq] at h
  have t : (half ρ σ * cfc log (half ρ σ)).trace.re =
      (1/2 : ℝ) * ((ρ * cfc log (half ρ σ)).trace.re + (σ * cfc log (half ρ σ)).trace.re) := by
    nth_rw 1 [half]
    rw [Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,Complex.smul_re,Complex.add_re]
    rfl
  unfold vonNeumann
  have d := pow_le_pow_left₀ (distance_mem hp hq tp tq).1 h 2
  linarith only [a,b,t,d,sq_nonneg (distance hp hm - distance hq hm)]

theorem strict (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (tp : ρ.trace = 1)
    (tq : σ.trace = 1)
    (he : 2 * vonNeumann 1 (half ρ σ) ≤ vonNeumann 1 ρ + vonNeumann 1 σ) : ρ = σ := by
  apply (distance_zero hp hq tp tq).mp
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [he,midpoint hp hq tp tq]) (sq_nonneg _))

end
end Theory.EntropyRigidity
