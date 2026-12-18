import math.Holevo

/-!
# Distinguishability under arbitrary finite channels and measurements

The Jordan decomposition gives a dimension-independent contraction
for every output space, even in a different universe.
-/
namespace Theory.TraceDistance
noncomputable section
open Matrix ClassicalContinuity Holevo QuantumChannels
open scoped ComplexOrder

variable {N Y : Type*} [Fintype N] [DecidableEq N] [Fintype Y]
  {ρ σ : Matrix N N ℂ} {E : Y → Matrix N N ℂ}

theorem readout_le (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    (tp : ρ.trace = 1) (tq : σ.trace = 1)
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) :
    variation (readout E ρ) (readout E σ) ≤ distance hp hq := by
  obtain ⟨P,N,hP,hN,e,t,_⟩ := jordan hp hq tp tq
  calc
    _ ≤ ∑ y, (P * E y).trace.re := by
      refine Finset.sum_le_sum fun y _ => ?_
      have a := congrArg (fun T => (T * E y).trace.re) e
      simp only [Matrix.sub_mul,trace_sub,Complex.sub_re] at a
      rw [readout,readout,a]
      exact max_le (sub_le_self _ (Capacity.trace_mul_posSemidef_nonneg N _ hN (he y)).1)
        (Capacity.trace_mul_posSemidef_nonneg P _ hP (he y)).1
    _ = distance hp hq := by
      rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,hs,Matrix.mul_one,t,Complex.ofReal_re]

variable {M : Type*} [Fintype M] [DecidableEq M] {Φ : Matrix N N ℂ →ₗ[ℂ] Matrix M M ℂ}

theorem channel_pos (h : IsChannel Φ) (hp : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨K,_,eq⟩ := h.kraus
  rw [eq]
  exact evolve_pos K hp

theorem contractive (h : IsChannel Φ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    distance (channel_pos h hp) (channel_pos h hq) ≤ distance hp hq := by
  obtain ⟨P,N,hP,hN,e,tr,_⟩ := jordan hp hq ha hb
  obtain ⟨U,eq⟩ := attained (channel_pos h hp) (channel_pos h hq)
    ((h.tp ρ).trans ha) ((h.tp σ).trans hb)
  rw [← eq]
  refine (variation_le_trace (channel_pos h hP) (channel_pos h hN)
    (by rw [← map_sub,e,map_sub]) U).trans_eq ?_
  rw [h.tp,tr, Complex.ofReal_re]

end
end Theory.TraceDistance
