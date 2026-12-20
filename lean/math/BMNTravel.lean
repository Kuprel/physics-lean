import math.BMNVariation

/-!
# Positive frequencies in both directions around the string
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real

def phase (w : ℝ) (k : ℤ) (p : Point) := w*p.1 + k*p.2

theorem seam (w : ℝ) (k : ℤ) (r : ℝ) :
    phase w k (r,π) = phase w k (r,-π) + k*(2*π) := by
  unfold phase
  ring

theorem timePhase (w : ℝ) (k : ℤ) (r σ : ℝ) :
    HasDerivAt (fun z => phase w k (z,σ)) w r := by
  simpa [phase] using! (((hasDerivAt_id' r).const_mul w).add_const (k*σ))

theorem spacePhase (w : ℝ) (k : ℤ) (r σ : ℝ) :
    HasDerivAt (fun z => phase w k (r,z)) (k:ℝ) σ := by
  simpa [phase] using! (((hasDerivAt_id' σ).const_mul (k:ℝ)).const_add (w*r))

def travel (w : ℝ) (k : ℤ) : Sheet where
  x p := cos (phase w k p)
  t p := -sin (phase w k p)*w
  s p := -sin (phase w k p)*k
  cx := by unfold phase; fun_prop
  ct := by unfold phase; fun_prop
  cs := by unfold phase; fun_prop
  time r σ := (timePhase w k r σ).cos
  space r σ := (spacePhase w k r σ).cos
  closed r := by rw [seam,cos_add_int_mul_two_pi]

theorem travel_mode (w : ℝ) (k : ℤ) : Mode (travel w k) w k where
  time r σ := by
    change HasDerivAt (fun z => -sin (phase w k (z,σ))*w) (-(w^2)*cos (phase w k (r,σ))) r
    rw [show -(w^2)*cos (phase w k (r,σ)) = -(cos (phase w k (r,σ))*w)*w by ring]
    exact (timePhase w k r σ).sin.neg.mul_const w
  space r σ := by
    change HasDerivAt (fun z => -sin (phase w k (r,z))*k)
      (-((k:ℝ)^2)*cos (phase w k (r,σ))) σ
    rw [show -((k:ℝ)^2)*cos (phase w k (r,σ)) = -(cos (phase w k (r,σ))*k)*k by ring]
    exact (spacePhase w k r σ).sin.neg.mul_const (k:ℝ)
  seam r := by simp only [travel,seam,sin_add_int_mul_two_pi]

theorem dispersion (g w : ℝ) (k : ℤ) :
    Stationary g (travel w k) ↔ w^2 = 1 + g*(k:ℝ)^2 :=
  (travel_mode w k).stationary_iff (by simp [travel,phase]) g

def frequency (g : ℝ) (n : ℕ) := √(1 + g*(n:ℝ)^2)

theorem frequency_pos {g : ℝ} (hg : 0 ≤ g) (n : ℕ) : 0 < frequency g n := by
  unfold frequency
  positivity

theorem both_directions {g w : ℝ} (hg : 0 ≤ g) (hw : 0 < w) (n : ℕ) :
    Stationary g (travel w n) ∧ Stationary g (travel w (-(n:ℤ))) ↔ w = frequency g n := by
  rw [dispersion,dispersion,Int.cast_neg,Int.cast_natCast,neg_sq,and_self,frequency]
  rw [eq_comm (a := w),Real.sqrt_eq_iff_eq_sq (by positivity) hw.le,eq_comm]

end
end Theory.PlaneWave
