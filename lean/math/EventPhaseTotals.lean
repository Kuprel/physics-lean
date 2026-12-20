import math.EventActionInterval
import math.EventAxisDeficit

/-!
# A quadratic constraint on two finite prefixes

The sum of the observed phases is measured in turns. In these
units the travelled angle to ray n is n minus the observed sum.
Its scaled extra time is the sum times the unknown ratio of the
two angular speeds. The unknown emission point cancels.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def spinRatio (F : Flash G) := √(G.A G.p)/F.ω
def turns (p : Pairs) (n : ℕ) := (∑ i ∈ Finset.range n, turn p i)/(2*π)
def excess (t x y k n : ℝ) :=
  (t*x)^2 + 2*(t*x)*(n-(1+t)*y) - (k-x)^2

theorem faster (F : Flash G) : 1 < spinRatio F := by
  rw [spinRatio,one_lt_div F.omega_pos]
  exact F.slower

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem elapsed (n : ℕ) :
    2*π*turns p n = F.ω*U.waitTime F (lap 0 n) := by
  rw [turns,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  simp_rw [fun i => (h.reads i).1]
  rw [← Finset.mul_sum,Receiver.sum_gaps,show (U.counter F).arrival 0 = U.duration F 0 by
    rw [Receiver.arrival,Receiver.impact_zero]; rfl]
  rfl

theorem angles (n : ℕ) :
    U.bend F (U.ray F (lap 0 n)) = 2*π*(n-turns p n) ∧
    U.extra F (U.ray F (lap 0 n)) = 2*π*(spinRatio F * turns p n) := by
  have g := (U.counter F).solves (lap_nonneg le_rfl n)
  change U.bend F (U.ray F (lap 0 n)) - -F.ω * U.waitTime F (lap 0 n) = lap 0 n at g
  constructor
  · rw [mul_sub,h.elapsed,sub_eq_iff_eq_add.mp g,lap]
    ring
  · change √(G.A G.p)*U.waitTime F (lap 0 n) = _
    rw [mul_left_comm (2*π),h.elapsed,spinRatio,← mul_assoc,div_mul_cancel₀ _ F.omega_pos.ne']

theorem partial_eq (n : ℕ) : deficit p n = 2*π*(n-(1+spinRatio F)*turns p n) := by
  have z := F.omega_pos
  rw [deficit,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    h.ratio,rate,turns,spinRatio]
  field_simp
  ring

theorem joint (k n : ℕ) :
    excess (spinRatio F) (turns p k) (turns p n) k n ≤ 0 := by
  have e := U.joint F ((U.counter F).valid (lap_nonneg le_rfl k))
    ((U.counter F).valid (lap_nonneg le_rfl n))
  change U.extra F (U.ray F (lap 0 k)) ^ 2 + 2*U.extra F (U.ray F (lap 0 k)) *
    (U.bend F (U.ray F (lap 0 n))-U.extra F (U.ray F (lap 0 n))) ≤
      U.bend F (U.ray F (lap 0 k)) ^ 2 at e
  rw [(h.angles k).1,(h.angles k).2,(h.angles n).1,(h.angles n).2] at e
  apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (2*π)^2)
  rw [excess]
  linarith only [e]

theorem below (n : ℕ) :
    (1+spinRatio F)*turn p n < 2*π := by
  have w := F.omega_pos
  have y := sqrt_pos.mpr (G.rising _ G.hp.le)
  have m : StrictMono (turn p) := by
    intro i j v
    rw [(h.reads i).1,(h.reads j).1]
    exact mul_lt_mul_of_pos_left ((U.counter F).gap_increases le_rfl v) F.omega_pos
  have k := (m (Nat.lt_succ_self n)).trans_le (m.monotone.ge_of_tendsto h.turn_limit _)
  rw [rate,div_mul_eq_mul_div,lt_div_iff₀ (add_pos y w)] at k
  rw [spinRatio,show 1+√(G.A G.p)/F.ω = (√(G.A G.p)+F.ω)/F.ω by field_simp; ring,
    div_mul_eq_mul_div,div_lt_iff₀ w]
  linarith only [k]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
