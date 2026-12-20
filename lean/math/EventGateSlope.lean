import math.EventFlashDelay

/-!
# A finite secant bound

The average time per angle of an arrival interval lies strictly
between the impacts of the two rays. The offset before the first
arrival is bounded by the first gap. This comparison uses neither
a source distance nor a limit in the winding index.
-/
namespace Theory.EventGeometry.Spherical.Optics.Receiver
noncomputable section
open Real Set

variable {G : Exterior} (R : Receiver G) {d : ℝ}

def head (d : ℝ) (j : ℕ) := R.impact (lap d j)
def advance (d : ℝ) (j : ℕ) := 2*π + R.Ω*R.gap d j
def mean (d : ℝ) (j : ℕ) := R.gap d j / R.advance d j

theorem advance_eq (p : 0 ≤ d) (j : ℕ) :
    R.advance d j = R.bend (R.head d (j+1)) - R.bend (R.head d j) := by
  have a := R.solves (lap_nonneg p j)
  have b := R.solves (lap_nonneg p (j+1))
  rw [phase] at a b
  rw [advance,gap,arrival,arrival,head,head,lap_step] at *
  linarith only [a,b]

theorem secant (p : 0 ≤ d) (j : ℕ) :
    0 < R.advance d j ∧ R.head d j < R.mean d j ∧ R.mean d j < R.head d (j+1) := by
  have y : lap d j < lap d (j+1) := by rw [lap_step]; linarith only [pi_pos]
  have v := lap_nonneg p j
  have k := R.comparison (R.valid v) (R.valid (lap_nonneg p (j+1))) (R.increasing v y)
  rw [mean,R.advance_eq p]
  exact ⟨k.1,(lt_div_iff₀ k.1).mpr k.2.1,(div_lt_iff₀ k.1).mpr k.2.2⟩

theorem after_radial (p : 0 ≤ d) : R.duration 0 ≤ R.arrival d := by
  by_cases h : d = 0
  · simp [h,arrival]
  have z := R.increasing le_rfl (lt_of_le_of_ne p (Ne.symm h))
  rw [R.impact_zero] at z
  have b := (R.comparison (zero_valid G) (R.valid p) z).2.1
  rw [zero_mul] at b
  exact (sub_pos.mp b).le

theorem first (p : d ∈ Icc (0:ℝ) (2*π)) :
    R.arrival d - R.duration 0 ≤ R.gap d 0 := by
  have g : R.gap d 0 = R.interval d := by simp [R.gap_eq,lap]
  rw [g]
  by_cases h : d = 0
  · rw [h,arrival,impact_zero,sub_self]
    exact (R.interval_pos le_rfl).le
  have z := R.increasing le_rfl (lt_of_le_of_ne p.1 (Ne.symm h))
  rw [R.impact_zero] at z
  have a := R.valid p.1
  have b := (R.comparison (zero_valid G) a z).2.2
  have k := R.solves p.1
  rw [phase] at k
  rw [R.straight,sub_zero] at b
  apply le_trans _ (R.interval_bounds p.1).1.le
  rw [arrival,boundAt,div_mul_eq_mul_div,le_div_iff₀ (R.denom a.1 a.2.le)]
  linarith only [b,mul_le_mul_of_nonneg_left p.2 z.le,
    congrArg (fun y => R.impact d*y) k]

theorem offset (p : d ∈ Icc (0:ℝ) (2*π)) (j : ℕ) :
    R.arrival (lap d j) - R.duration 0 ≤ (j+1:ℝ)*R.gap d j := by
  induction j with
  | zero => simpa [lap] using R.first p
  | succ j h =>
    have z := mul_le_mul_of_nonneg_left
      (R.gap_increases p.1 (Nat.lt_succ_self j)).le (by positivity : (0:ℝ) ≤ j+1+1)
    rw [Nat.cast_succ]
    have k : R.arrival (lap d (j+1)) - R.arrival (lap d j) = R.gap d j := rfl
    linarith only [z,h,k]

end
end Theory.EventGeometry.Spherical.Optics.Receiver
