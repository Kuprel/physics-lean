import math.EntropyVariations
import math.StaticExperiments

/-!
# Replica entropy from normalized boundary readings

Use the nonzero probabilities of a finite resolution. Compute the
derivative of the negative log of the power sum on both sides of
replica number one. The competing lengths are an arbitrary set
of real numbers, with no homology condition.
-/
namespace Theory
noncomputable section
open Filter Topology Real Set Shannon

namespace ReplicaReadings

variable {N : ℕ}

def trace (p : Fin N → ℝ) (n : ℝ) := ∑ i, exp (n * log (p i))
def angle (n : ℝ) := 2 * π * (n-1)

theorem power_sum {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (n : ℝ) :
    trace p n = ∑ i, p i ^ n := by
  simp only [trace, Real.rpow_def_of_pos (hp _), mul_comm n]

theorem derivative {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    HasDerivAt (fun n => -log (trace p n)) (shannon 1 p) 1 := by
  have norm : trace p 1 = 1 := by simp [power_sum hp,hn]
  have d : HasDerivAt (trace p) (∑ i, p i * log (p i)) 1 := by
    unfold trace
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa [exp_log (hp i),mul_comm] using
      (((hasDerivAt_id' (1:ℝ)).mul_const (log (p i))).exp)
  simpa [shannon,norm] using! (d.log (by rw [norm]; exact one_ne_zero)).neg

/-- Reversal symmetry to first order forces the derivative to vanish. -/
theorem stationary_of_reversal {bulk : ℝ → ℝ} {b : ℝ}
    (d : HasDerivAt bulk b 1)
    (reversal : Tendsto (fun t => t⁻¹ * (bulk (1+t) - bulk (1-t))) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt bulk 0 1 := by
  have plus : HasDerivAt (fun t => bulk (1+t)) (b * 1) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt bulk (b) (1+0) by simpa using d)
      ((hasDerivAt_id' (0:ℝ)).const_add 1)
  have minus : HasDerivAt (fun t => bulk (1-t)) (b * (-1)) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt bulk (b) (1-0) by simpa using d)
      ((hasDerivAt_id' (0:ℝ)).const_sub 1)
  have test : HasDerivAt (fun t => bulk (1+t) - bulk (1-t)) 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [zero_add,add_zero,sub_zero,sub_self,smul_eq_mul] using reversal
  have e := (plus.sub minus).unique test
  have z : b = 0 := by linarith
  rwa [z] at d

theorem least_iff {S : Set ℝ} {x : ℝ} : IsLeast S x ↔
    x ∈ S ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → x ≤ y + ε := by
  constructor
  · exact fun h => ⟨h.1,fun y hy ε hε => (h.2 hy).trans (le_add_of_nonneg_right hε.le)⟩
  · rintro ⟨hx,near⟩
    refine ⟨hx,fun y hy => ?_⟩
    by_contra! lt
    linarith [near y hy ((x-y)/2) (by linarith)]

end ReplicaReadings
end
end Theory
