import math.EventPhaseOrder

/-!
# A prediction in the opposite direction after finitely many gates

Only the reference stream must begin at the radial front. The
prediction applies to any initial azimuth at the same radius and
with the same emission radius. The only energy condition is `Factor.small`, part of `Recorded`.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {δ : ℝ} {n j : ℕ}

def Window (U : Factor G) (F : Flash G) (j : ℕ) :=
  ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ n ≥ j,
    2.86 < √F.orbit.vertical * U.withMotion F δ n ∧
    √F.orbit.vertical * U.withMotion F δ n < 3 ∧
    1.499 < √F.orbit.vertical * U.against F δ n ∧
    √F.orbit.vertical * U.against F δ n < 1.55

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem speeds (b : 1.5 ≤ turn p j) : spinRatio F < 3.19 := by
  have m := faster F
  linarith only [h.below j,pi_lt_d4,
    mul_le_mul_of_nonneg_left b (by linarith only [m] : 0 ≤ 1+spinRatio F)]

theorem window (s : 3.099 < spinRatio F) (w : 0 < j) (b : 1.499 < turn p j) :
    Window U F j := by
  intro δ d n a
  have g := F.omega_pos
  have x := U.shift_order F d.1 (w.trans_le a)
  have t : 1.499 < F.ω*(U.counter F).gap 0 n := by
    rw [(h.reads j).1] at b
    exact b.trans_le (mul_le_mul_of_nonneg_left
      (((U.counter F).gap_increases le_rfl).monotone a) g.le)
  have z : 1.499 < U.turnAgainst F δ n :=
    t.trans_le (mul_le_mul_of_nonneg_left ((U.counter F).gap_shift (sub_nonneg.mpr d.2) n) g.le)
  have u : 0 < U.turnWith F δ n :=
    mul_pos g (by rw [Receiver.gap_eq]; exact (U.co F).interval_pos (lap_nonneg d.1 n))
  obtain ⟨r,l⟩ := U.ceilings F d n
  rw [U.phase_with,U.phase_against]
  refine ⟨?_,?_,by linarith only [z],?_⟩
  · by_contra! e
    dsimp only at x
    linarith only [x,mul_le_mul_of_nonneg_left t.le pi_pos.le,mul_le_mul_of_nonneg_left t.le u.le,
      mul_le_mul_of_nonneg_right e (by linarith only [pi_gt_d4] : 0 ≤ π-1.499),pi_lt_d4]
  · linarith only [r,mul_lt_mul_of_pos_right s u,pi_lt_d4]
  · linarith only [l,mul_lt_mul_of_pos_right s (by linarith only [z] : 0 < U.turnAgainst F δ n),
      pi_lt_d4]

theorem four_window (a : four p) (b : 1.5 ≤ turn p 1) :
    3.099 < spinRatio F ∧ spinRatio F < 3.19 ∧ Window U F 1 :=
  ⟨h.four_bound a,h.speeds b,h.window (h.four_bound a) one_pos (by linarith only [b])⟩

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
