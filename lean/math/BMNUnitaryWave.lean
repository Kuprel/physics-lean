import math.BMNUnits
import math.BMNModesBasis

/-!
# A normalized phase convention on the two-letter chain
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Real Finset
variable {J n : ℕ}

def cosine (J n : ℕ) : Line J := fun p => cos ((2*(p.val:ℝ)+1) * angle J n)

theorem cosine_eq (J n : ℕ) :
    cosine J n = ((-1:ℝ)^n) • standing J (angle J n) := by
  funext i
  simp only [cosine,Pi.smul_apply,smul_eq_mul,standing]
  rw [show (2*(i.val:ℝ)+1) * angle J n =
    ((J:ℝ)+1)*angle J n + (2*i.val-J)*angle J n by ring,cos_add,resonance,
    nodes,cos_nat_mul_pi,zero_mul,sub_zero]

def scale (J n : ℕ) : ℝ := √(2/(((J:ℝ)+1)*Modes.multiplicity n))

def mode (J n : ℕ) := scale J n • cosine J n

theorem mode_even (J n : ℕ) : EvenLine (mode J n) := by
  rw [mode,cosine_eq]
  exact ((standing_even _ _).smul _).smul _

theorem mode_eigen (hJ : 2 ≤ J) (n : ℕ) :
    first J *ᵥ mode J n = eigen (angle J n) • mode J n := by
  rw [mode,cosine_eq,mulVec_smul,mulVec_smul,length_eigen hJ]
  module

theorem zero_mean (hn : 0 < n) (h : 2*n ≤ J) :
    ∑ p ∈ range (J+1), cos (2*((2*(p:ℝ)+1)*angle J n)) = 0 := by
  let θ := angle J n
  let F (p : ℕ) := sin (4*(p:ℝ)*θ)
  have s : 0 < sin (2*θ) := sin_pos_of_pos_of_lt_pi
    (by unfold θ angle; positivity) (by unfold θ; linarith [angle_lt h])
  have step (p : ℕ) : 2*sin (2*θ)*cos (2*((2*(p:ℝ)+1)*angle J n)) =
      F (p+1) - F p := by
    unfold F
    rw [sin_sub_sin,Nat.cast_add,Nat.cast_one,
      show (4*((p:ℝ)+1)*θ - 4*p*θ)/2 = 2*θ by ring,
      show (4*((p:ℝ)+1)*θ + 4*p*θ)/2 = 2*((2*p+1)*θ) by ring]
  have last : F (J+1) = 0 := by
    rw [show F (J+1) = sin (2*(2*(((J:ℝ)+1)*angle J n))) by
      unfold F θ; push_cast; ring_nf,sin_two_mul,sin_two_mul,resonance]
    ring
  apply mul_left_cancel₀ (show 2*sin (2*θ) ≠ 0 by positivity)
  rw [mul_zero,mul_sum]
  simp only [step,sum_range_sub,last]
  simp [F]

theorem cosine_norm (h : 2*n ≤ J) :
    cosine J n ⬝ᵥ cosine J n = ((J:ℝ)+1)*Modes.multiplicity n/2 := by
  by_cases e : n = 0
  · simp [dotProduct,cosine,e,angle,Modes.multiplicity,Gap]
  have hz := zero_mean (Nat.pos_of_ne_zero e) h
  simp only [cos_two_mul,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one] at hz
  have eq : cosine J n ⬝ᵥ cosine J n =
      ∑ p ∈ range (J+1), cos ((2*(p:ℝ)+1)*angle J n)^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [dotProduct,cosine,sq]
  rw [eq,Modes.multiplicity,ite_eq_right e]
  linarith

theorem mode_norm (h : 2*n ≤ J) : mode J n ⬝ᵥ mode J n = 1 := by
  have a := Modes.multiplicity_pos n
  rw [mode,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,scale,
    sq_sqrt (by positivity),cosine_norm h]
  field_simp


theorem distinct {m : ℕ} (h : m < n) (hn : 2*n ≤ J) :
    eigen (angle J m) < eigen (angle J n) := by
  have a : 0 ≤ angle J m := by unfold angle; positivity
  have b : angle J m < angle J n := by
    unfold angle
    gcongr
  have s : 0 ≤ sin (angle J m) := sin_nonneg_of_nonneg_of_le_pi a
    (by linarith [angle_lt hn,pi_pos])
  have t := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (angle_lt hn).le b
  unfold eigen
  gcongr

theorem left_action (hJ : 2 ≤ J) (m : ℕ) (v : Line J) :
    mode J m ⬝ᵥ first J *ᵥ v = eigen (angle J m) * (mode J m ⬝ᵥ v) := by
  have r : (first J)ᵀ = first J := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ((jump_symmetric J 1).smul (star_trivial (4:ℝ))).eq
  rw [dotProduct_mulVec,← mulVec_transpose,r,mode_eigen hJ,smul_dotProduct,smul_eq_mul]

theorem orthonormal (hJ : 2 ≤ J) {m : ℕ} (hm : 2*m ≤ J) (hn : 2*n ≤ J) :
    mode J m ⬝ᵥ mode J n = if m = n then 1 else 0 := by
  by_cases d : m = n
  · subst m
    simpa only [ite_true] using mode_norm hn
  rw [ite_eq_right d]
  have e : eigen (angle J m) ≠ eigen (angle J n) := by
    rcases lt_or_gt_of_ne d with a|a
    · exact (distinct a hn).ne
    · exact (distinct a hm).ne'
  have r := left_action hJ m (mode J n)
  rw [mode_eigen hJ,dotProduct_smul,smul_eq_mul] at r
  exact (mul_eq_zero.mp (show (eigen (angle J m) - eigen (angle J n)) *
    (mode J m ⬝ᵥ mode J n) = 0 by rw [sub_mul,← r,sub_self])).resolve_left (sub_ne_zero.mpr e)

end
end Theory.PlaneWave.Comparison
