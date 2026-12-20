import math.BMNThreeChain

/-!
# The second derivative of the standing wave at a resonance
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def bend (J : ℕ) (x : ℝ) : Line J :=
  fun i => -cos ((2*(i.val:ℝ)-J)*x)*(2*(i.val:ℝ)-J)^2

def acceleration (x : ℝ) := 32*(cos x^2-sin x^2)

def stress (J : ℕ) (x : ℝ) := -16*((J:ℝ)+1)*cos (((J:ℝ)+1)*x)*cos x

theorem tangent_deriv (i : Gap J) (x : ℝ) :
    HasDerivAt (fun t => tangent J t i) (bend J x i) x := by
  convert! ((((hasDerivAt_id' x).const_mul (2*(i.val:ℝ)-J)).sin).neg.mul_const
    (2*(i.val:ℝ)-J)) using 1
  unfold bend
  ring

theorem bend_even (J : ℕ) (x : ℝ) : EvenLine (bend J x) := by
  intro p hp
  rw [read_at _ hp,read_at _ (Nat.sub_le J p)]
  simp only [bend,Nat.cast_sub hp,show 2*((J:ℝ)-p)-J = -(2*p-J:ℝ) by ring,
    neg_mul,cos_neg,neg_sq]

theorem velocity_deriv (x : ℝ) : HasDerivAt velocity (acceleration x) x := by
  convert! ((hasDerivAt_sin x).const_mul 32).mul (hasDerivAt_cos x) using 1
  unfold acceleration
  ring

theorem pressure_deriv (J n : ℕ) :
    HasDerivAt (pressure J) (stress J (angle J n)) (angle J n) := by
  let x := angle J n
  have a : HasDerivAt (fun t : ℝ => ((J:ℝ)+1)*t) ((J:ℝ)+1) x := by
    simpa using! (hasDerivAt_id' x).const_mul ((J:ℝ)+1)
  convert! ((((a.cos.const_mul ((J:ℝ)+1)).mul (hasDerivAt_sin x)).add
    (a.sin.mul (hasDerivAt_cos x))).const_mul (-8:ℝ)) using 1
  dsimp only [x,stress]
  rw [resonance]
  ring

theorem bend_equation (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    first J *ᵥ bend J x = acceleration x • standing J x +
      (2*velocity x) • tangent J x + eigen x • bend J x + stress J x • edge J := by
  dsimp only
  let x := angle J n
  funext i
  have l : HasDerivAt (fun t => (first J *ᵥ tangent J t) i)
      ((first J *ᵥ bend J x) i) x := by
    simp only [mulVec,dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (tangent_deriv j x).const_mul _
  have r := (((velocity_deriv x).mul (standing_deriv i x)).add
    ((eigen_deriv x).mul (tangent_deriv i x))).add ((pressure_deriv J n).mul_const (edge J i))
  simp_rw [tangent_equation hJ] at l
  have k := l.unique r
  rw [show angle J n = x from rfl] at k ⊢
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination k

end
end Theory.PlaneWave.ThreeLoop
