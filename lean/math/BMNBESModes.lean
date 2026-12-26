import math.BMNBESOdd
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The angular moments of the linear and cubic powers
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real intervalIntegral

def evenCos (k : ℕ) (x : ℝ) := cos ((2*(k:ℝ))*x)
def sinPair (k : ℕ) (x : ℝ) := harmonicS k x * sin x
def cosPair (k : ℕ) (x : ℝ) := harmonicC k x * cos x

theorem evenCos_mean (k : ℕ) :
    mean π (evenCos k) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · subst k
    simp [evenCos,mean,pi_ne_zero]
  unfold evenCos
  rw [ite_eq_right h,mean,integral_comp_mul_left cos (by positivity),integral_cos]
  rw [show 2*(k:ℝ)*π = (↑(2*k):ℝ)*π by push_cast; rfl,sin_nat_mul_pi]
  simp

theorem evenCos_cont (k : ℕ) : Continuous (evenCos k) := by unfold evenCos; fun_prop

theorem sinPair_cont (k : ℕ) : Continuous (sinPair k) := by
  unfold sinPair harmonicS
  fun_prop

theorem paired_angles (k : ℕ) (x : ℝ) :
    evenCos k x = cosPair k x + sinPair k x ∧
    evenCos (k+1) x = cosPair k x - sinPair k x := by
  simp only [evenCos,cosPair,sinPair,harmonicC,harmonicS]
  have a : 2*(k:ℝ)*x = oddIndex k*x-x := by unfold oddIndex; push_cast; ring
  have b : 2*(↑(k+1):ℝ)*x = oddIndex k*x+x := by unfold oddIndex; push_cast; ring
  rw [a,b,cos_sub,cos_add]
  exact ⟨rfl,rfl⟩

theorem sinPair_mean (k : ℕ) :
    mean π (sinPair k) = if k = 0 then 1/2 else 0 := by
  have a : sinPair k = fun x => (1/2:ℝ)*(evenCos k x-evenCos (k+1) x) := by
    funext x
    rw [(paired_angles k x).1,(paired_angles k x).2]
    ring
  rw [a,mean_mul,mean_sub π (evenCos_cont _) (evenCos_cont _),evenCos_mean,evenCos_mean,
    ite_eq_right (Nat.succ_ne_zero _)]
  split <;> ring

theorem cosPair_mean (k : ℕ) :
    mean π (cosPair k) = if k = 0 then 1/2 else 0 := by
  have a : cosPair k = fun x => (1/2:ℝ)*(evenCos k x+evenCos (k+1) x) := by
    funext x
    rw [(paired_angles k x).1,(paired_angles k x).2]
    ring
  rw [a,mean_mul,mean_add π (evenCos_cont _) (evenCos_cont _),evenCos_mean,evenCos_mean,
    ite_eq_right (Nat.succ_ne_zero _)]
  split <;> ring

theorem sin_square_mean (k : ℕ) :
    mean π (fun x => harmonicS k x ^ 2) = 1/2 := by
  have e (x : ℝ) : harmonicS k x^2 = (1/2:ℝ)*(evenCos 0 x-evenCos (oddIndex k) x) := by
    rw [harmonicS,evenCos,evenCos,mul_assoc 2 (oddIndex k:ℝ) x,cos_two_mul_eq_one_sub]
    simp
  simp_rw [e]
  rw [mean_mul,mean_sub π (evenCos_cont _) (evenCos_cont _),evenCos_mean,evenCos_mean]
  simp [oddIndex]

theorem odd_start (x : ℝ) : harmonicS 0 x = sin x := by simp [harmonicS,oddIndex]

theorem odd_next (x : ℝ) : harmonicS 1 x = 3*sin x-4*sin x^3 := by
  norm_num [harmonicS,oddIndex,sin_three_mul]

theorem cubic_first (k : ℕ) :
    mean π (fun x => harmonicS k x * sin x^3) =
      (3*mean π (sinPair k) - mean π (fun x => harmonicS k x * harmonicS 1 x))/4 := by
  have a (x : ℝ) : harmonicS k x * sin x^3 =
      (1/4:ℝ)*(3*sinPair k x-harmonicS k x*harmonicS 1 x) := by
    rw [sinPair,odd_next]
    ring
  simp_rw [a]
  rw [mean_mul,mean_sub (f := fun x => 3*sinPair k x) π (continuous_const.mul (sinPair_cont k))
    (show Continuous (fun x => harmonicS k x * harmonicS 1 x) by unfold harmonicS; fun_prop),
    mean_mul]
  ring

theorem cubic_zero : mean π (fun x => harmonicS 0 x * sin x^3) = 3/8 := by
  rw [cubic_first,show (fun x => harmonicS 0 x * harmonicS 1 x) = sinPair 1 by
    funext x; rw [odd_start,mul_comm,sinPair],sinPair_mean,sinPair_mean]
  norm_num

theorem cubic_one : mean π (fun x => harmonicS 1 x * sin x^3) = -1/8 := by
  rw [cubic_first,sinPair_mean]
  simp_rw [← sq]
  rw [sin_square_mean]
  norm_num

end
end Theory.PlaneWave.BES
