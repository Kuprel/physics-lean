import math.BMNStanding

/-!
# Differentiating the endpoint residual
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def tangent (J : ℕ) (θ : ℝ) : Line J :=
  fun i => -sin ((2*(i.val:ℝ)-J)*θ)*(2*(i.val:ℝ)-J)

def velocity (θ : ℝ) := 32*sin θ*cos θ

def pressure (J : ℕ) (θ : ℝ) :=
  -8*(((J:ℝ)+1)*cos (((J:ℝ)+1)*θ)*sin θ + sin (((J:ℝ)+1)*θ)*cos θ)

theorem differentiate_cos (c θ : ℝ) :
    HasDerivAt (fun x => cos (c*x)) (-sin (c*θ)*c) θ := by
  simpa using! ((hasDerivAt_id' θ).const_mul c).cos

theorem standing_deriv (i : Gap J) (θ : ℝ) :
    HasDerivAt (fun x => standing J x i) (tangent J θ i) θ :=
  differentiate_cos _ _

theorem tangent_even (J : ℕ) (θ : ℝ) : EvenLine (tangent J θ) := by
  intro p hp
  rw [read_at _ (Nat.sub_le J p),read_at _ hp]
  simp only [tangent,Nat.cast_sub hp,show 2*((J:ℝ)-p)-J = -(2*p-J:ℝ) by ring,
    neg_mul,sin_neg]
  ring

theorem eigen_deriv (θ : ℝ) : HasDerivAt eigen (velocity θ) θ := by
  rw [show velocity θ = 16*(2*sin θ^(2-1:ℕ)*cos θ) by unfold velocity; norm_num; ring]
  exact ((hasDerivAt_sin θ).pow 2).const_mul 16

theorem mismatch_deriv (J : ℕ) (θ : ℝ) :
    HasDerivAt (mismatch J) (pressure J θ) θ := by
  have a : HasDerivAt (fun x : ℝ => ((J:ℝ)+1)*x) ((J:ℝ)+1) θ := by
    simpa using! (hasDerivAt_id' θ).const_mul ((J:ℝ)+1)
  have d := (a.sin.const_mul (-8:ℝ)).mul (hasDerivAt_sin θ)
  have e : pressure J θ =
      -8*(cos (((J:ℝ)+1)*θ)*(J+1))*sin θ + -8*sin (((J:ℝ)+1)*θ)*cos θ := by
    unfold pressure
    ring
  rw [e]
  exact d

theorem tangent_equation (hJ : 2 ≤ J) (θ : ℝ) :
    first J *ᵥ tangent J θ =
      velocity θ • standing J θ + eigen θ • tangent J θ + pressure J θ • edge J := by
  funext i
  have l : HasDerivAt (fun x => (first J *ᵥ standing J x) i)
      ((first J *ᵥ tangent J θ) i) θ := by
    simp only [mulVec,dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (standing_deriv j θ).const_mul (first J i j)
  have r := ((eigen_deriv θ).mul (standing_deriv i θ)).add
    ((mismatch_deriv J θ).mul_const (edge J i))
  simp_rw [residual hJ] at l
  exact l.unique r

end
end Theory.PlaneWave
