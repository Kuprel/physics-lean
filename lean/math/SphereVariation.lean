import math.GrothendieckThree

/-!
# Two opposite rational perturbations on the sphere

A rational parametrization gives the exact difference of the two
perturbed scores from the central one. After dividing by the step
squared, the denominator is continuous and everywhere positive.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section

abbrev Vec := Fin 3 → ℝ
def dp (x y : Vec) : ℝ := ∑ k, x k * y k
def sq (x : Vec) := dp x x
def orth (x : Dir) (u : Vec) : Prop := dp x.val u = 0

theorem dp_self (x : Dir) : dp x.val x.val = 1 := by
  simpa only [dp,pow_two] using x.property

theorem sq_nn (u : Vec) : 0 ≤ sq u :=
  by unfold sq dp; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

theorem polar (x u y v : Vec) (a b c d : ℝ) :
    dp (fun k => a*x k + b*u k) (fun k => c*y k + d*v k) =
      a*c*dp x y + a*d*dp x v + b*c*dp u y + b*d*dp u v := by
  simp only [dp,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def den (u : Vec) (t : ℝ) := 1+t^2*sq u
def step (x : Dir) (u : Vec) (t : ℝ) : Vec :=
  fun k => (1-t^2*sq u)/den u t * x.val k + 2*t/den u t * u k

theorem positive (u : Vec) (t : ℝ) : 0 < den u t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nn u))

theorem unit (x : Dir) (u : Vec) (h : orth x u) (t : ℝ) : sq (step x u t) = 1 := by
  have e : dp u x.val = 0 := by simpa only [dp,mul_comm] using (show dp x.val u = 0 from h)
  unfold orth at h
  change dp _ _ = _
  unfold step
  rw [polar,dp_self,h,e]
  change _ + _ * sq u = _
  have n := (positive u t).ne'
  field_simp
  unfold den
  ring

def ray (x : Dir) (u : Vec) (h : orth x u) (t : ℝ) : Dir :=
  ⟨step x u t,by simpa only [sq,dp,pow_two] using unit x u h t⟩

def bend (x y : Dir) (u v : Vec) :=
  2*dp u v - (sq u + sq v)*dp x.val y.val

theorem central (x y : Dir) (u v : Vec) (hu : orth x u) (hv : orth y v) (t : ℝ) :
    dp (ray x u hu t).val (ray y v hv t).val +
      dp (ray x u hu (-t)).val (ray y v hv (-t)).val - 2*dp x.val y.val =
    4*t^2*(bend x y u v/(den u t*den v t)) := by
  have hu' := (positive u t).ne'
  have hv' := (positive v t).ne'
  unfold ray step
  simp only [polar,bend,show den u (-t) = den u t by simp [den],
    show den v (-t) = den v t by simp [den]]
  field_simp
  unfold den
  ring
end
end Theory.TangentScore
