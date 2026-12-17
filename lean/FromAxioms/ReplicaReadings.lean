import FromAxioms.EntropyVariations
import FromAxioms.PhysicalSources
import FromAxioms.Shannon

/-!
# Replica entropy from normalized boundary readings

Use the nonzero probabilities of a finite resolution. Compute the
derivative of the negative log of the power sum on both sides of
replica number one. The competing lengths are those of homologous
curves at the original geometry.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Real Set SourceNode Shannon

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

end ReplicaReadings

/-- The action calibration is local in replica number. The angular
work and the boundary moment are read separately. No entropy or
entropy derivative enters the protocol. -/
structure SourceNode.A19.replica {N : ℕ} (p : Fin N → ℝ) (G ℏ : ℝ)
    (A bulk curve : ℝ → ℝ) (lengths : Set ℝ) : Prop where
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  boundary : A =ᶠ[𝓝 1] fun n => -log (ReplicaReadings.trace p n)
  variation : DifferentiableAt ℝ bulk 1
  reversal : Tendsto (fun t => t⁻¹ * (bulk (1+t) - bulk (1-t))) (𝓝[≠] 0) (𝓝 0)
  smooth : DifferentiableAt ℝ curve 1
  member : curve 1 ∈ lengths
  compare : ∀ s ∈ lengths, ∀ ε : ℝ, 0 < ε → curve 1 ≤ s + ε
  seam : A =ᶠ[𝓝 1] fun n => bulk n + ReplicaReadings.angle n * curve n / (8*π*G*ℏ)

namespace ReplicaReadings
variable {N : ℕ} {p : Fin N → ℝ} {G ℏ : ℝ} {A bulk curve : ℝ → ℝ} {lengths : Set ℝ}

theorem stationary (h : A19.replica p G ℏ A bulk curve lengths) :
    HasDerivAt bulk 0 1 := by
  have d := h.variation.hasDerivAt
  have plus : HasDerivAt (fun t => bulk (1+t)) (deriv bulk 1 * 1) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt bulk (deriv bulk 1) (1+0) by simpa using d)
      ((hasDerivAt_id' (0:ℝ)).const_add 1)
  have minus : HasDerivAt (fun t => bulk (1-t)) (deriv bulk 1 * (-1)) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt bulk (deriv bulk 1) (1-0) by simpa using d)
      ((hasDerivAt_id' (0:ℝ)).const_sub 1)
  have test : HasDerivAt (fun t => bulk (1+t) - bulk (1-t)) 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [zero_add,add_zero,sub_zero,sub_self,smul_eq_mul] using h.reversal
  have e := (plus.sub minus).unique test
  have z : deriv bulk 1 = 0 := by linarith
  rwa [z] at d

theorem least (h : A19.replica p G ℏ A bulk curve lengths) : IsLeast lengths (curve 1) := by
  refine ⟨h.member,fun x hx => ?_⟩
  by_contra! lt
  linarith [h.compare x hx ((curve 1 - x)/2) (by linarith)]

theorem defect (h : A19.replica p G ℏ A bulk curve lengths) :
    A =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / (4*G*ℏ) := by
  filter_upwards [h.seam] with n hn
  rw [hn,angle,show 8*π*G*ℏ = (2*π)*(4*G*ℏ) by ring,mul_assoc (2*π),
    mul_div_mul_left _ _ (by positivity : 2*π ≠ 0)]

theorem entropy (h : A19.replica p G ℏ A bulk curve lengths) :
    HasDerivAt A (shannon 1 p) 1 :=
  (derivative h.pos h.total).congr_of_eventuallyEq h.boundary

theorem ryu_takayanagi (h : A19.replica p G ℏ A bulk curve lengths) :
    shannon 1 p = sInf lengths / (4*G*ℏ) :=
  EntropyVariations.replica (entropy h) (stationary h) h.smooth (least h).csInf_eq.symm (defect h)

theorem interval {L ℓ ε : ℝ} (h : A19.replica p G 1 A bulk curve lengths)
    (arc : IsLeast lengths (Holography.surfaceLength L ℓ ε)) :
    PhysicalInputs.IntervalRule (shannon 1 p) L G ℓ ε := by
  simpa [PhysicalInputs.IntervalRule,arc.csInf_eq] using ryu_takayanagi h

end ReplicaReadings
end
end FromAxioms
