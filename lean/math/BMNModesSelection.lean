import math.BMNModesFourier

/-!
# Momentum conservation from integrating the interaction
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Sphere Finset

theorem mean_sum {ι : Type} (S : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i, Continuous (F i)) :
    mean (fun σ => ∑ i ∈ S, F i σ) = ∑ i ∈ S, mean (F i) := by
  unfold mean
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _),sum_div]

theorem averaged_cos (k : ℤ) (a d : ℝ) :
    mean (fun σ => a*cos ((k:ℝ)*σ+d)) = if k = 0 then a*cos d else 0 := by
  unfold mean
  by_cases z : k = 0
  · subst k
    simp only [Int.cast_zero,zero_mul,zero_add,ite_true,intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  rw [ite_eq_right z,intervalIntegral.integral_const_mul]
  have h : (∫ σ in -π..π, cos ((k:ℝ)*σ+d)) = 0 := by
    rcases lt_or_gt_of_ne z with h|h
    · have e : k = -(k.natAbs:ℤ) := by omega
      have r (σ : ℝ) : cos ((k:ℝ)*σ+d) = cos ((k.natAbs:ℝ)*σ + -d) := by
        rw [← cos_neg]
        congr 1
        rw [show (k:ℝ) = -(k.natAbs:ℝ) by exact_mod_cast e]
        ring
      simp_rw [r]
      exact Sphere.harmonic (by omega) _
    have e : (k:ℝ) = (k.toNat:ℝ) := by exact_mod_cast (by omega : k = (k.toNat:ℤ))
    rw [e,Sphere.harmonic (by omega)]
  rw [h,mul_zero,zero_div]

theorem averaged_tone (p : Packet) (g t : ℝ) (q r : Link) :
    mean (fun σ => tone p g t σ q r) =
    if q.1 + r.1 = q.2 + r.2 then tone p g t 0 q r else 0 := by
  have e : mismatch q r = 0 ↔ q.1+r.1 = q.2+r.2 := by unfold mismatch; omega
  unfold tone
  conv_lhs => enter [1,σ]; rw [split_phase]
  simp only [averaged_cos,e]

def coeff (g : ℝ) (i k j l : ℤ) :=
  if i+k = j+l then coupling g (i,j) (k,l) else 0

theorem selected (S : Band) (p : Packet) (g t : ℝ) :
    mean (fun σ => quartic (alongString S p g t σ) g) =
      ∑ q ∈ S ×ˢ S, ∑ r ∈ S ×ˢ S,
        if q.1+r.1 = q.2+r.2 then tone p g t 0 q r else 0 := by
  have c (q r : Link) : Continuous (fun σ => tone p g t σ q r) := by
    unfold tone contrast angleAt
    fun_prop
  have d (q : Link) : Continuous (fun σ => ∑ r ∈ S ×ˢ S, tone p g t σ q r) :=
    continuous_finsetSum _ fun r _ => c q r
  simp_rw [local_tones]
  rw [mean_sum _ d]
  apply sum_congr rfl
  intro q _
  rw [mean_sum _ (c q)]
  exact sum_congr rfl fun r _ => averaged_tone p g t q r


def symbol (S : Band) (p : Packet) (g t : ℝ) :=
  ∑ q ∈ S ×ˢ S, ∑ r ∈ S ×ˢ S, coeff g q.1 r.1 q.2 r.2 *
    (p.amplitude q.1 * p.amplitude r.1 * p.amplitude q.2 * p.amplitude r.2) *
      cos (contrast p g t 0 q + contrast p g t 0 r)

theorem packet_deriv (S : Band) (p : Packet) (g t : ℝ) :
    HasDerivAt (curveEnergy (alongString S p g t) g) (symbol S p g t) 0 := by
  have d : HasDerivAt (curveEnergy (alongString S p g t) g)
      (mean fun σ => quartic (alongString S p g t σ) g) 0 := by
    apply curve_deriv
    all_goals
      simp only [combine,synthesis,interference,contrast,angleAt]
      fun_prop
  apply d.congr_deriv
  rw [selected,symbol]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  unfold tone factor coeff
  split <;> ring

end
end Theory.PlaneWave.Modes
