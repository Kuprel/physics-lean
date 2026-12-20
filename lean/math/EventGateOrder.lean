import math.EventGateSlope
import math.EventGatePair

/-!
# Comparing windings that run in opposite directions

A single gap against the orbital motion supplies a threshold for
gaps with the motion. Earlier and later indices give opposite
strict inequalities. Both receivers below describe the same
laboratory at the arrivals of one flash.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} (U : Factor G) (F : Flash G) {δ : ℝ} {j n : ℕ}

def turnWith (δ : ℝ) (j : ℕ) := F.ω*(U.co F).gap δ j
def turnAgainst (δ : ℝ) (j : ℕ) := F.ω*(U.counter F).gap (2*π-δ) j

theorem phase_with (δ : ℝ) (j : ℕ) :
    √F.orbit.vertical*U.withMotion F δ j = U.turnWith F δ j := by
  rw [F.oscillator,withMotion,← mul_assoc,div_mul_cancel₀ _ F.clock_pos.ne',turnWith]

theorem phase_against (δ : ℝ) (j : ℕ) :
    √F.orbit.vertical*U.against F δ j = U.turnAgainst F δ j := by
  rw [F.oscillator,against,← mul_assoc,div_mul_cancel₀ _ F.clock_pos.ne',turnAgainst]

theorem signed_phase (u : ℝ) :
    (U.co F).phase u = (U.counter F).phase u -
      2*F.ω*((U.counter F).duration u - (U.counter F).duration 0) := by
  simp only [Receiver.phase,co,counter]
  ring

theorem ahead (a : 0 ≤ δ) (b : δ ≤ 2*π) (k : j+2 ≤ n) :
    (U.counter F).head (2*π-δ) (j+1) ≤ (U.co F).head δ n := by
  have c := lap_nonneg (sub_nonneg.mpr b) (j+1)
  have d := lap_nonneg a n
  have v : lap (2*π-δ) (j+1) ≤ lap δ n := by
    have e : (j:ℝ)+2 ≤ n := by exact_mod_cast k
    rw [lap,lap,Nat.cast_succ]
    linarith only [a,mul_le_mul_of_nonneg_left e pi_pos.le]
  rw [Receiver.head,Receiver.head,← (U.co F).strict.le_iff_le ((U.counter F).valid c)
    ((U.co F).valid d),U.signed_phase,(U.co F).solves d,(U.counter F).solves c]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) F.omega_pos.le)
    (sub_nonneg.mpr ((U.counter F).after_radial c)))).trans v

theorem behind (a : 0 ≤ δ) (b : δ ≤ 2*π)
    (k : lap δ (n+1) + 2*(j+1:ℝ)*U.turnAgainst F δ j ≤ lap (2*π-δ) j) :
    (U.co F).head δ (n+1) ≤ (U.counter F).head (2*π-δ) j := by
  have u : 2*π-δ ∈ Icc (0:ℝ) (2*π) := ⟨sub_nonneg.mpr b,sub_le_self _ a⟩
  have c := lap_nonneg a (n+1)
  have d := lap_nonneg u.1 j
  rw [Receiver.head,Receiver.head,← (U.co F).strict.le_iff_le ((U.co F).valid c)
    ((U.counter F).valid d),(U.co F).solves c,U.signed_phase,(U.counter F).solves d]
  have z := mul_le_mul_of_nonneg_left ((U.counter F).offset u j) F.omega_pos.le
  rw [turnAgainst] at k
  unfold Receiver.arrival at z
  linarith only [k,z]

theorem enough (a : 0 ≤ δ) (b : δ ≤ 2*π) (k : 2*n+5 ≤ j)
    (s : U.turnAgainst F δ j ≤ π/2) :
    (U.co F).head δ (n+1) ≤ (U.counter F).head (2*π-δ) j := by
  apply U.behind F a b
  have h : 2*(n:ℝ)+5 ≤ j := by exact_mod_cast k
  rw [lap,lap,Nat.cast_succ]
  linarith only [b,mul_le_mul_of_nonneg_left h pi_pos.le,
    mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ j+1)]

theorem mean_order (a : 0 ≤ δ) (b : δ ≤ 2*π) (n j : ℕ) :
    (U.co F).mean δ n < (U.counter F).mean (2*π-δ) j ↔
      U.turnWith F δ n*(π-U.turnAgainst F δ j) < π*U.turnAgainst F δ j := by
  rw [Receiver.mean,Receiver.mean,
    div_lt_div_iff₀ ((U.co F).secant a n).1 ((U.counter F).secant (sub_nonneg.mpr b) j).1,
    ← mul_lt_mul_iff_right₀ F.omega_pos]
  simp only [Receiver.advance,turnWith,turnAgainst,co,counter]
  constructor <;> intro w <;> linarith only [w]

theorem mean_reverse (a : 0 ≤ δ) (b : δ ≤ 2*π) (n j : ℕ) :
    (U.counter F).mean (2*π-δ) j < (U.co F).mean δ n ↔
      π*U.turnAgainst F δ j < U.turnWith F δ n*(π-U.turnAgainst F δ j) := by
  rw [Receiver.mean,Receiver.mean,
    div_lt_div_iff₀ ((U.counter F).secant (sub_nonneg.mpr b) j).1 ((U.co F).secant a n).1,
    ← mul_lt_mul_iff_right₀ F.omega_pos]
  simp only [Receiver.advance,turnWith,turnAgainst,co,counter]
  constructor <;> intro w <;> linarith only [w]

end
end Theory.EventGeometry.Spherical.Radial.Factor
