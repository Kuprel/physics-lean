import math.EventGatePrefix
import math.EventGateRatio

/-!
# Finite comparisons with overlapping intervals

The average time per angle increases if both impacts increase.
For readings below the specified threshold, the third pair of
consecutive rays against the motion already bounds the first
pair with the motion. No initial azimuth is supplied.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {G : Exterior} (U : Factor G) (F : Flash G)
    {δ : ℝ} {n j : ℕ}

theorem overlap (d : δ ∈ Icc (0:ℝ) (2*π))
    (a : (U.co F).head δ n < (U.counter F).head (2*π-δ) j)
    (b : (U.co F).head δ (n+1) < (U.counter F).head (2*π-δ) (j+1)) :
    U.turnWith F δ n*(π-U.turnAgainst F δ j) < π*U.turnAgainst F δ j := by
  apply (U.mean_order F d.1 d.2 n j).mp
  have p := sub_nonneg.mpr d.2
  exact (U.trace F).slide ((U.co F).valid (lap_nonneg d.1 n))
    ((U.co F).valid (lap_nonneg d.1 (n+1))) ((U.counter F).valid (lap_nonneg p j))
    ((U.counter F).valid (lap_nonneg p (j+1))) a b ((U.co F).head_strict d.1 n)
    ((U.co F).secant d.1 n).2.2 ((U.counter F).secant p j).2.1
    ((U.co F).angular_time d.1 n) ((U.counter F).angular_time p j)

theorem head_before (d : δ ∈ Icc (0:ℝ) (2*π)) {i : ℕ}
    (v : 2*π*((U.counter F).arrival (lap (2*π-δ) i)-(U.counter F).duration 0) ≤
      lap (2*π-δ) i*(U.counter F).gap (2*π-δ) j)
    (e : π*lap δ n < lap (2*π-δ) i * (π-U.turnAgainst F δ j)) :
    (U.co F).head δ n < (U.counter F).head (2*π-δ) i := by
  have a := lap_nonneg d.1 n
  have b := lap_nonneg (sub_nonneg.mpr d.2) i
  rw [Receiver.head,Receiver.head,← (U.co F).strict.lt_iff_lt ((U.co F).valid a)
    ((U.counter F).valid b),(U.co F).solves a,U.signed_phase,(U.counter F).solves b]
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  rw [turnAgainst] at e
  unfold Receiver.arrival at v
  linarith only [e,mul_le_mul_of_nonneg_left v F.omega_pos.le]

private theorem enough_laps {t : ℝ} (b : δ ≤ 2*π) (v : t < π/3) (e : 3*(n+1) ≤ 2*j) :
    π*lap δ n < lap (2*π-δ) j * (π-t) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : 3*((n:ℝ)+1) ≤ 2*j := by exact_mod_cast e
  have k : 3*lap δ n ≤ 2*lap (2*π-δ) j := by
    rw [lap,lap]
    linarith only [b,mul_le_mul_of_nonneg_left h pi_pos.le]
  have w : 0 < lap (2*π-δ) j := add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left k pi_pos.le,mul_lt_mul_of_pos_left v w]

theorem first_pairs (d : δ ∈ Icc (0:ℝ) (2*π)) (k : 3*n+4 ≤ 2*j)
    (s : U.turnAgainst F δ j < π/3) : U.turnWith F δ n < π/2 := by
  have p := sub_nonneg.mpr d.2
  have l := U.head_before F d ((U.counter F).initial_span p j)
    (enough_laps (n:=n) d.2 s (by omega))
  have u := U.head_before F d ((U.counter F).through p j)
    (enough_laps (n:=n+1) d.2 s (by omega))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ π - U.turnAgainst F δ j by linarith only [s,pi_pos])
  linarith only [U.overlap F d l u,mul_lt_mul_of_pos_left s pi_pos]

theorem four_ratios (h : U.small F) (d : δ ∈ Icc (0:ℝ) (2*π))
    {Q B : Mat} (o : Normal.Aligned Q) (a : Normal.Aligned B)
    (k : 3*n+4 ≤ 2*j)
    (v : Normal.ratio (U.counterPair F h Q δ j) < exp (-2*π)) :
    Normal.ratio (U.coPair F h B δ n) < exp (-π) := by
  have p := U.first_pairs F d k ((U.trigger F h d o j).mp v)
  have g : 0 < U.turnWith F δ n := by
    rw [← U.phase_with]
    exact mul_pos (sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive)) (((U.delays F d).1.1 n).1)
  have b := (Normal.ratio_test (U.site F h) a (U.withMotion F δ n) 0)
  rw [mul_zero,add_zero,mul_one,U.vertical,U.phase_with] at b
  exact b.mpr (cos_pos_of_mem_Ioo ⟨by linarith only [g,pi_pos],p⟩)

end
end Theory.EventGeometry.Spherical.Radial.Factor
