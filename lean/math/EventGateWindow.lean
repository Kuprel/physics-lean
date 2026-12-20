import math.EventGateOrder

/-!
# Predicting intervals of the opposite family from a single finite gate

A measured counter-rotating phase determines a threshold without
knowledge of the mass, radial metric, launch radius, or azimuth.
For any finite index j all co-rotating intervals after j+1 exceed
it. If the phase is at most a quarter period the indices n with
2n+5 ≤ j fall below it.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

def Normal.boundary (p : Normal.PairRead) :=
  π*Normal.phase p/(π-Normal.phase p)

namespace Radial.Factor

variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)
  {δ : ℝ} {n j : ℕ} {Q B : Mat}

def coPair (B : Mat) (δ : ℝ) (n : ℕ) :=
  Normal.gatePair (U.site F h) B (U.withMotion F δ n)

theorem earlier (d : δ ∈ Icc (0:ℝ) (2*π)) (k : 2*n+5 ≤ j)
    (v : U.turnAgainst F δ j ≤ π/2) :
    U.turnWith F δ n*(π-U.turnAgainst F δ j) < π*U.turnAgainst F δ j := by
  apply (U.mean_order F d.1 d.2 n j).mp
  exact ((U.co F).secant d.1 n).2.2.trans
    ((U.enough F d.1 d.2 k v).trans_lt
      ((U.counter F).secant (sub_nonneg.mpr d.2) j).2.1)

theorem later (d : δ ∈ Icc (0:ℝ) (2*π)) (k : j+2 ≤ n) :
    π*U.turnAgainst F δ j < U.turnWith F δ n*(π-U.turnAgainst F δ j) := by
  apply (U.mean_reverse F d.1 d.2 n j).mp
  exact ((U.counter F).secant (sub_nonneg.mpr d.2) j).2.2.trans
    ((U.ahead F d.1 d.2 k).trans_lt ((U.co F).secant d.1 n).2.1)

theorem phase_window (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (j : ℕ) :
    let p := U.counterPair F h Q δ j
    (∀ n : ℕ, j+2 ≤ n → Normal.boundary p < √F.orbit.vertical * U.withMotion F δ n) ∧
      (Normal.phase p ≤ π/2 → Normal.boundary p ≤ π ∧
        ∀ n : ℕ, 2*n+5 ≤ j → √F.orbit.vertical * U.withMotion F δ n < Normal.boundary p) := by
  have b := (U.counter_phase F d j).2
  rw [U.phase_against] at b
  have z : Normal.phase (U.counterPair F h Q δ j) = U.turnAgainst F δ j :=
    (U.counter_read F h o d j).1
  dsimp only [Normal.boundary]
  rw [z]
  constructor
  · intro i k
    rw [U.phase_with,div_lt_iff₀ (sub_pos.mpr b)]
    exact U.later F d k
  · intro v
    refine ⟨?_,?_⟩
    · rw [div_le_iff₀ (sub_pos.mpr b)]
      exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
    intro i k
    rw [U.phase_with,lt_div_iff₀ (sub_pos.mpr b)]
    exact U.earlier F d k v

theorem early_read (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q)
    (a : Normal.Aligned B) (k : 2*n+5 ≤ j)
    (v : Normal.phase (U.counterPair F h Q δ j) ≤ π/2) :
    let q := U.coPair F h B δ n
    let p := U.counterPair F h Q δ j
    Normal.phase q < Normal.boundary p ∧ Normal.strength q = Normal.strength p ∧
      Normal.duration q = U.withMotion F δ n := by
  obtain ⟨u,w⟩ := (U.phase_window F h d o j).2 v
  have t : √F.orbit.vertical * U.withMotion F δ n ∈ Ioo (0:ℝ) π :=
    ⟨mul_pos (sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive))
      (((U.delays F d).1.1 n).1),(w n k).trans_le u⟩
  rw [← U.vertical F h] at t
  have r := Normal.recover_gate _ a t
  rw [U.vertical] at r
  exact ⟨r.1.trans_lt (w n k),r.2.1.trans (U.counter_read F h o d j).2.1.symm,r.2.2⟩

end Radial.Factor
end
end Theory.EventGeometry.Spherical
