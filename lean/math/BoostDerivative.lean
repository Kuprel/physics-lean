import math.BoostSweep

/-!
# The two monotone branches of boosted energy

The time component is positive throughout a nonzero forward orbit.
Its rapidity derivative is strictly increasing and can vanish at
at most one rapidity.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

def velocity (p : V) (s : ℝ) := B s p 0

theorem energy_deriv (p : V) (s : ℝ) :
    HasDerivAt (fun r => energy r p) (velocity p s) s := by
  simp only [expression,velocity,first]
  rw [add_comm (cosh s * p 0)]
  exact ((Real.hasDerivAt_cosh s).mul_const _).add ((Real.hasDerivAt_sinh s).mul_const _)

theorem velocity_deriv (p : V) (s : ℝ) :
    HasDerivAt (velocity p) (energy s p) s := by
  simp only [funext fun t => show velocity p t = _ from first t p,expression]
  rw [add_comm (cosh s * p 3)]
  exact ((Real.hasDerivAt_cosh s).mul_const _).add ((Real.hasDerivAt_sinh s).mul_const _)

theorem positive_energy {p : V} (a : future p) (h : 0 < p 3) (s : ℝ) :
    0 < energy s p := by
  have k : |sinh s * p 0| < cosh s * p 3 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (bound a) (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hyperbolic s) h)
  rw [expression]
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp ((abs_lt.mp k).1)

theorem velocity_increasing {p : V} (a : future p) (h : 0 < p 3) : StrictMono (velocity p) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(velocity_deriv p s).deriv]
  exact positive_energy a h s

theorem equal_values {p : V} (a : future p) (h : 0 < p 3) {s t : ℝ}
    (k : s < t) (e : energy s p = energy t p) : velocity p s < 0 ∧ 0 < velocity p t := by
  obtain ⟨x,b,c⟩ := exists_hasDerivAt_eq_slope (fun y => energy y p) (velocity p)
    k (fun y _ => (energy_deriv p y).continuousAt.continuousWithinAt)
    (fun y _ => energy_deriv p y)
  rw [e,sub_self,zero_div] at c
  have w := velocity_increasing a h
  exact ⟨(w b.1).trans_eq c,c.symm.trans_lt (w b.2)⟩

end
end Theory.BoostAxis
