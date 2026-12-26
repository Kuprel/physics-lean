import Mathlib
import math.Irreducible

/-!
# The subtracted dispersion relation for a massive electron

Use positive spacelike Q = |q|². Take the one-loop absorptive density
above the pair threshold as the spectral input. The once-subtracted
form vanishes at Q = 0. Cancelling the Coulomb pole leaves a weighted
superposition of massive resolvents with masses 2mt, t ≥ 1.
-/
namespace Theory.Uehling
noncomputable section
open Real Set Filter MeasureTheory Topology

def spectral (m s : ℝ) := (1 + 2*m^2/s)*√(1-4*m^2/s)
def weight (t : ℝ) := (1 + 1/(2*t^2))*√(t^2-1)/t^2
def mass (m t : ℝ) := 2*m*t
def pole (m Q t : ℝ) := weight t * (Q+(mass m t)^2)⁻¹

def dispersion (α m Q : ℝ) :=
  α/(3*π) * Q * ∫ s in Ioi (4*m^2), spectral m s / (s * (Q+s))

theorem subtraction (α m : ℝ) : dispersion α m 0 = 0 := by simp [dispersion]

variable {m t : ℝ}

theorem weight_bounds (ht : 1 < t) : 0 < weight t ∧ weight t ≤ 3/2 := by
  have hp : 0 < t := by linarith
  have hs : 0 < t^2-1 := by nlinarith
  have h₁ : 1 + 1/(2*t^2) ≤ 3/2 := by field_simp; nlinarith
  have h₂ : √(t^2-1) ≤ t^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _,by nlinarith [sq_nonneg (t^2-1)]⟩
  unfold weight
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  exact mul_le_mul h₁ h₂ (by positivity) (by norm_num)

theorem threshold_range (hm : 0 < m) :
    (fun t => (mass m t)^2) '' Ioi (1:ℝ) = Ioi (4*m^2) := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 1 < t at ht
    change 4*m^2 < (2*m*t)^2
    nlinarith [mul_pos (sq_pos_of_pos hm) (show 0 < t^2-1 by nlinarith)]
  · intro hs
    change 4*m^2 < s at hs
    refine ⟨√s/(2*m),?_,?_⟩
    · rw [mem_Ioi,lt_div_iff₀ (by positivity),one_mul]
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    · dsimp only
      rw [mass,mul_div_cancel₀ _ (by positivity),Real.sq_sqrt (by nlinarith)]

theorem spectral_weight (hm : 0 < m) (ht : 1 < t) :
    spectral m ((mass m t)^2) = t*weight t := by
  have hp : 0 < t := by linarith
  have h : 1-4*m^2/(mass m t)^2 = (t^2-1)/t^2 := by unfold mass; field_simp; ring
  rw [spectral,h,Real.sqrt_div (by nlinarith) _,Real.sqrt_sq hp.le,weight,mass]
  field_simp



theorem reparametrize (hm : 0 < m) {Q : ℝ} (hQ : 0 ≤ Q) :
    (∫ s in Ioi (4*m^2), spectral m s / (s * (Q+s))) =
      2 * ∫ t in Ioi (1:ℝ), pole m Q t := by
  have hd (t : ℝ) (_ : t ∈ Ioi (1:ℝ)) :
      HasDerivWithinAt (fun t => (mass m t)^2) (8*m^2*t) (Ioi 1) t := by
    unfold mass
    convert (((hasDerivAt_id' t).const_mul (2*m)).pow 2).hasDerivWithinAt (s := Ioi 1) using 1
    all_goals try rfl
    ring
  have hi : StrictMonoOn (fun t => (mass m t)^2) (Ioi 1) := by
    intro a ha b _ h
    have hp : 0 < a := zero_lt_one.trans ha
    unfold mass
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h (by positivity)) (by positivity) (by decide)
  rw [← threshold_range hm,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injOn,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := zero_lt_one.trans ht
  dsimp only
  rw [smul_eq_mul,abs_of_pos (by positivity),spectral_weight hm ht,pole,mass]
  field_simp
  ring

theorem resolvent (hm : 0 < m) {Q : ℝ} (hQ : 0 < Q) (α : ℝ) :
    dispersion α m Q / Q = 2*α/(3*π) * ∫ t in Ioi (1:ℝ), pole m Q t := by
  rw [dispersion,reparametrize hm hQ.le]
  field_simp


end
end Theory.Uehling
