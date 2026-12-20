import math.EventPhaseTest
import math.EventGateSlide

/-!
# Changing the viewing direction after the finite rate test

At zero offset the first counter-rotating ray is radial. A positive
offset increases the phase of a fixed counter-rotating gap. In the
other direction the two endpoint impacts both increase, starting
with the first nonradial ray.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital Optics

namespace Optics.Receiver
variable {G : Exterior} (R : Receiver G) {δ : ℝ}

theorem gap_shift (a : 0 ≤ δ) (j : ℕ) : R.gap 0 j ≤ R.gap δ j := by
  rcases a.eq_or_lt with e|e
  · rw [← e]
  have k (n : ℕ) : R.head 0 n < R.head δ n :=
    R.increasing (lap_nonneg le_rfl n) (by rw [lap,lap]; linarith only [e])
  have w : R.mean 0 j < R.mean δ j :=
    R.toTravel.slide (R.valid (lap_nonneg le_rfl j)) (R.valid (lap_nonneg le_rfl (j+1)))
      (R.valid (lap_nonneg a j)) (R.valid (lap_nonneg a (j+1))) (k _) (k _)
      (R.head_strict le_rfl j) ((R.secant le_rfl j).2.2) ((R.secant a j).2.1)
      (R.angular_time le_rfl j) (R.angular_time a j)
  rw [mean,mean,div_lt_div_iff₀ (R.secant le_rfl j).1 (R.secant a j).1] at w
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  unfold advance at w
  linarith only [w]

end Optics.Receiver

namespace Radial.Factor
open AxisSurvey
variable {G : Exterior} (U : Factor G) (F : Flash G) {δ : ℝ} {j : ℕ}

theorem pass (a : 0 ≤ δ) (v : 0 < j) :
    (U.counter F).head 0 j < (U.co F).head δ j := by
  have p : 0 < lap 0 j := by rw [lap]; positivity
  have h : lap 0 j ≤ lap δ j := by rw [lap,lap]; linarith
  have b := (U.counter F).valid p.le
  have m := ((U.counter F).comparison (zero_valid _) b ((U.counter F).impact_pos p)).2.1
  rw [zero_mul] at m
  rw [Receiver.head,Receiver.head,← (U.co F).strict.lt_iff_lt b
    ((U.co F).valid (lap_nonneg a j)),U.signed_phase,(U.co F).solves (lap_nonneg a j),
    (U.counter F).solves p.le]
  exact (sub_lt_self _ (mul_pos (mul_pos (by norm_num) F.omega_pos) m)).trans_le h

theorem shift_order (a : 0 ≤ δ) (v : 0 < j) :
    let z := F.ω*(U.counter F).gap 0 j
    π*z < U.turnWith F δ j*(π-z) := by
  have y : (U.counter F).mean 0 j < (U.co F).mean δ j :=
    (U.trace F).slide ((U.counter F).valid (lap_nonneg le_rfl j))
      ((U.counter F).valid (lap_nonneg le_rfl (j+1)))
      ((U.co F).valid (lap_nonneg a j)) ((U.co F).valid (lap_nonneg a (j+1)))
      (U.pass F a v) (U.pass F a (Nat.succ_pos j)) ((U.counter F).head_strict le_rfl j)
      ((U.counter F).secant le_rfl j).2.2 ((U.co F).secant a j).2.1
      ((U.counter F).angular_time le_rfl j) ((U.co F).angular_time a j)
  rw [Receiver.mean,Receiver.mean,
    div_lt_div_iff₀ ((U.counter F).secant le_rfl j).1 ((U.co F).secant a j).1,
    ← mul_lt_mul_iff_right₀ F.omega_pos] at y
  dsimp only [Receiver.advance,turnWith,co,counter] at *
  linarith only [y]

theorem ceilings (a : δ ∈ Icc (0:ℝ) (2*π)) (n : ℕ) :
    (spinRatio F-1)*U.turnWith F δ n < 2*π ∧
    (spinRatio F+1)*U.turnAgainst F δ n < 2*π := by
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have z := F.omega_pos
  have c := F.clock_pos
  have r := F.slower
  obtain ⟨x,y⟩ := U.delays F a
  have m := (x.1 n).2
  have k := (y.1 n).2
  rw [withMotion,Flash.longer,mul_lt_mul_iff_right₀ c,lt_div_iff₀ (sub_pos.mpr r)] at m
  rw [against,Flash.shorter,mul_lt_mul_iff_right₀ c,lt_div_iff₀ (add_pos b z)] at k
  rw [turnWith,turnAgainst,spinRatio,← mul_assoc,← mul_assoc,sub_mul,add_mul,
    div_mul_cancel₀ _ z.ne',one_mul]
  exact ⟨by linarith only [m],by linarith only [k]⟩

end Radial.Factor
end
end Theory.EventGeometry.Spherical
