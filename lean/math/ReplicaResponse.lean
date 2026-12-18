import math.CanonicalEnergy
import math.EntropySignals
import math.ReplicaReadings

/-!
# Spectral fluctuations and replica entropy

The replica moment of a finite spectrum is a partition function with
information content as energy. Its negative logarithm has entropy as
its slope at one and minus the variance as its second derivative.
We also separate the calculus of the angular defect from the observed
identification of the boundary and bulk actions.
-/
noncomputable section
namespace Theory
open Real Filter Topology Set Shannon

namespace CanonicalEnergy

variable {I : Type*} [Fintype I] [Nonempty I] (E : I → ℝ) (b : ℝ)

theorem centered_variance :
    variance E b = (∑ i, exp (b * -E i) * (E i - energy E b)^2) / Z E b := by
  have h : ∑ i, exp (b * -E i) * (E i - energy E b)^2 =
      second E b - numerator E b * (2 * energy E b) + Z E b * (energy E b)^2 := by
    unfold second numerator Z
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h,variance,energy]
  field_simp [(positive E b).ne']
  ring

theorem variance_nonneg : 0 ≤ variance E b := by
  rw [centered_variance]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (exp_pos _).le (sq_nonneg _)) (positive E b).le

theorem variance_zero_iff :
    variance E b = 0 ↔ ∀ i j, E i = E j := by
  rw [centered_variance,div_eq_zero_iff,or_iff_left (positive E b).ne']
  constructor
  · intro h
    have z (i : I) : E i = energy E b := by
      have r := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (exp_pos (b * -E j)).le (sq_nonneg (E j - energy E b)))).mp h
        i (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp r).resolve_left (exp_pos _).ne'))
    exact fun i j => (z i).trans (z j).symm
  · intro eq
    apply Finset.sum_eq_zero
    intro i _
    have h : numerator E b = Z E b * E i := by
      rw [numerator,Z,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [eq j i]
    have k : energy E b = E i := by
      rw [energy,h,mul_comm, mul_div_cancel_right₀ _ (positive E b).ne']
    simp [k]

end CanonicalEnergy

namespace ReplicaReadings
open CanonicalEnergy EntropyReadings

variable {N : ℕ}

def information (p : Fin N → ℝ) (i : Fin N) := -log (p i)
def action (p : Fin N → ℝ) (n : ℝ) := -log (trace p n)

theorem trace_eq_partition (p : Fin N → ℝ) :
    trace p = Z (information p) := by
  ext n
  simp only [trace,Z,information,neg_neg]

theorem action_response (p : Fin (N+1) → ℝ) (n : ℝ) :
    HasDerivAt (action p) (energy (information p) n) n := by
  unfold action
  rw [trace_eq_partition]
  simpa only [neg_neg] using! (first (information p) n).neg

theorem curvature (p : Fin (N+1) → ℝ) (n : ℝ) :
    deriv (deriv (action p)) n = -variance (information p) n := by
  have h : deriv (action p) = energy (information p) :=
    funext fun t => (action_response p t).deriv
  rw [h]
  exact (change _ _).deriv

theorem curvature_nonpos (p : Fin (N+1) → ℝ) (n : ℝ) :
    deriv (deriv (action p)) n ≤ 0 := by
  rw [curvature]
  exact neg_nonpos.mpr (variance_nonneg _ _)

/-- Vanishing curvature at even a single replica number detects a
uniform spectrum on the support. -/
theorem flat_iff {p : Fin (N+1) → ℝ} (hp : ∀ i, 0 < p i) (n : ℝ) :
    deriv (deriv (action p)) n = 0 ↔ ∀ i j, p i = p j := by
  rw [curvature,neg_eq_zero,variance_zero_iff]
  constructor
  · intro h i j
    have e : log (p i) = log (p j) := neg_inj.mp (h i j)
    exact (exp_log (hp i)).symm.trans ((congrArg exp e).trans (exp_log (hp j)))
  · intro h i j
    unfold information
    rw [h i j]

/-- Any positive normalized finite spectrum can be used as input by
choosing its logarithms as scores. -/
theorem of_scores (u : Fin (N+1) → ℝ) :
    HasDerivAt (action (probabilities u)) (shannon 1 (probabilities u)) 1 :=
  derivative (probabilities_pos u) (probabilities_total u (Nat.succ_pos _))

theorem entropy_as_energy (u : Fin (N+1) → ℝ) :
    shannon 1 (probabilities u) = energy (information (probabilities u)) 1 :=
  (of_scores u).unique (action_response _ _)

variable {G ℏ : ℝ} {A bulk curve : ℝ → ℝ} {lengths : Set ℝ}

theorem angle_defect
    (seam : A =ᶠ[𝓝 1] fun n => bulk n + angle n * curve n / (8*π*G*ℏ)) :
    A =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / (4*G*ℏ) := by
  filter_upwards [seam] with n hn
  rw [hn,angle,show 8*π*G*ℏ = (2*π)*(4*G*ℏ) by ring,mul_assoc (2*π),
    mul_div_mul_left _ _ (by positivity : 2*π ≠ 0)]

/-- Eliminate the intermediate action when both readings coincide
near replica number one. -/
theorem matched_iff (p : Fin N → ℝ) :
    (∃ F : ℝ → ℝ, (F =ᶠ[𝓝 1] action p) ∧
      F =ᶠ[𝓝 1] fun n => bulk n + angle n * curve n / (8*π*G*ℏ)) ↔
    action p =ᶠ[𝓝 1] fun n => bulk n + angle n * curve n / (8*π*G*ℏ) := by
  constructor
  · rintro ⟨_,h,k⟩
    exact h.symm.trans k
  · exact fun h => ⟨_,Filter.EventuallyEq.rfl,h⟩

theorem length_law {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (seam : action p =ᶠ[𝓝 1] fun n => bulk n + angle n * curve n / (8*π*G*ℏ))
    (reverse : Tendsto (fun t => t⁻¹ * (bulk (1+t) - bulk (1-t))) (𝓝[≠] 0) (𝓝 0))
    (hc : ContinuousAt curve 1) (least : IsLeast lengths (curve 1)) :
    HasDerivAt bulk 0 1 ∧ shannon 1 p = sInf lengths / (4*G*ℏ) := by
  have d : HasDerivAt (action p) (shannon 1 p) 1 := derivative hp total
  have h := angle_defect seam
  have stationary := stationary_of_reversal (EntropyVariations.bulk_derivative d hc h) reverse
  exact ⟨stationary,EntropyVariations.replica d stationary hc least.csInf_eq.symm h⟩

end ReplicaReadings
end Theory
