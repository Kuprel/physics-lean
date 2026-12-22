import math.AdSDelayScale

/-!
# A moving comparison radius with exponential displacement

For an initial radius x and metric coefficient c, solve
dr/dB = c + K(r−x)/x in the elapsed boundary time B. The same
formula can run from the starting sphere towards either time end.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

def delayRadius (x c K D : ℝ) :=
  x + (x*c/K)*(exp (K*D/x)-1)

variable {x y c K D L σ : ℝ}

@[simp] theorem delay_zero (x c K : ℝ) : delayRadius x c K 0 = x := by
  simp [delayRadius]

theorem delay_mono (p : 0 < x) (q : 0 ≤ c) (a : 0 < K) :
    Monotone (delayRadius x c K) := by
  intro v w h
  unfold delayRadius
  gcongr

theorem delay_factor (p : 0 < x) (a : 0 < K) (c D : ℝ) :
    c + K*(delayRadius x c K D - x)/x = c * exp (K*D/x) := by
  rw [delayRadius,add_sub_cancel_left]
  field_simp
  ring

theorem delay_change (p : 0 < x) (a : 0 < K) (c D : ℝ) :
    HasDerivAt (delayRadius x c K) (c * exp (K*D/x)) D := by
  have h := (((((hasDerivAt_id' D).const_mul K).div_const x).exp.sub_const 1).const_mul
    (x*c/K)).const_add x
  apply h.congr_deriv
  field_simp

theorem delay_room (p : 0 < x) (q : 0 ≤ c) (a : 0 < K)
    (w : c * exp (K*D/x) ≤ L) :
    delayRadius x c K D ≤ x + L*x/K := by
  have b := (delay_factor p a c D).le.trans w
  have j := (div_le_iff₀ p).mp
    (show K*(delayRadius x c K D-x)/x ≤ L by linarith only [q,b])
  rw [← sub_le_iff_le_add',le_div_iff₀ a]
  linarith only [j]

def travel (s : Evolution) (t σ u : ℝ) :=
  σ * (boundaryTime s u - boundaryTime s t)

def guide (s : Evolution) (t σ x c K u : ℝ) :=
  delayRadius x c K (travel s t σ u)

theorem guide_deriv (s : Evolution) (t σ : ℝ) (p : 0 < x) (a : 0 < K) (c u : ℝ) :
    HasDerivAt (guide s t σ x c K)
      (σ * s.speed (u,π/2) * (c + K*(guide s t σ x c K u - x)/x)) u := by
  have h := (((clock_rate s u).sub_const (boundaryTime s t)).const_mul σ)
  have d := (delay_change p a c (travel s t σ u)).comp u h
  apply d.congr_deriv
  rw [guide,delay_factor p a,mul_comm]

@[simp] theorem guide_start (s : Evolution) (t σ x c K : ℝ) :
    guide s t σ x c K t = x := by simp [guide,travel]

end
end Theory.AdSConcentration
