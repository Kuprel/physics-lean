import math.EventFlashPath
import math.EventFlashDelay

/-!
# One observer, two sequences of arrivals

Choose the angular origin of the observer at the radial arrival.
A fixed offset δ in [0,2π] labels a worldline. The two rays with
winding index n have angles differing from the same moving azimuth
by 2πn and -2π(n+1), respectively.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital Matrix

theorem Site.motion (S : Site) :
    S.velocityVector = ![(√S.q)⁻¹,0,0,√S.a/√S.q] := by
  have z := sqrt_pos.mpr S.positive
  have u := S.rider.pos
  have e := S.root_pos
  have a := S.hr
  have w : S.rider.g/S.lapse = (√S.q)⁻¹ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity),div_pow,S.gamma_sq,S.root_sq,
      inv_pow,sq_sqrt S.positive.le,div_right_comm,div_self S.lapse_pos.ne',one_div]
  funext i
  fin_cases i <;> simp [velocityVector,localFrame,staticFrame,Observer.boost,w]
  change S.speed/S.r = _
  rw [speed]
  field_simp

namespace Optics.Flash
variable {G : Exterior} (F : Flash G)

def x := F.o^2
theorem above : G.p < F.x := by
  have e := pow_lt_pow_left₀ F.outer (sqrt_nonneg G.p) (show 2 ≠ 0 by decide)
  rwa [sq_sqrt G.p_pos.le] at e

def orbit := G.site F.x F.above
def ω := √(G.A F.x)
def clock := √(G.Q F.x)
def co : Receiver G := ⟨F.trace,F.ω,sqrt_lt_sqrt (G.rising _ (G.hp.trans F.above).le).le
  (G.anti G.hp.le (G.hp.trans F.above).le F.above)⟩
def counter : Receiver G := ⟨F.trace,-F.ω,lt_of_le_of_lt (neg_nonpos.mpr (sqrt_nonneg _))
  (sqrt_pos.mpr (G.rising _ G.hp.le))⟩

theorem clock_pos : 0 < F.clock := sqrt_pos.mpr (G.intercept_pos F.above)
theorem omega_pos : 0 < F.ω := sqrt_pos.mpr (G.rising _ (G.hp.trans F.above).le)
theorem slower : F.ω < √(G.A G.p) := F.co.slower

theorem rider :
    F.orbit.r = F.o ∧ F.orbit.velocityVector = ![F.clock⁻¹,0,0,F.ω/F.clock] ∧
    F.orbit.along F.orbit.velocityVector = 0 := by
  refine ⟨sqrt_sq (radial_pos (F.inner.trans F.span)).le,?_,F.orbit.geodesic⟩
  rw [orbit,Site.motion,G.site_q]
  rfl

def position (δ t : ℝ) := δ+F.ω*(t-travel G F.s F.o 0)

theorem both {δ : ℝ} (a : 0 ≤ δ) (b : δ ≤ 2*π) (n : ℕ) :
    Flight G F.s F.o (F.co.impact (lap δ n)) (F.co.arrival (lap δ n))
      (F.position δ (F.co.arrival (lap δ n)) + 2*π*n) ∧
    Flight G F.s F.o (-F.counter.impact (lap (2*π-δ) n)) (F.counter.arrival (lap (2*π-δ) n))
      (F.position δ (F.counter.arrival (lap (2*π-δ) n)) - 2*π*(n+1 : ℝ)) := by
  have c := F.hit F.co rfl (lap_nonneg a n) (σ:=1) (by norm_num)
  have d := F.hit F.counter rfl (lap_nonneg (sub_nonneg.mpr b) n) (σ:=-1) (by norm_num)
  simp only [one_mul] at c
  simp only [neg_one_mul] at d
  have z : F.co.arrival 0 = travel G F.s F.o 0 := by rw [Receiver.arrival,Receiver.impact_zero]; rfl
  have w : F.counter.arrival 0 = travel G F.s F.o 0 := by
    rw [Receiver.arrival,Receiver.impact_zero]; rfl
  rw [z,show F.co.Ω = F.ω from rfl] at c
  rw [w,show F.counter.Ω = -F.ω from rfl] at d
  unfold position
  constructor
  · rw [show δ + F.ω*(F.co.arrival (lap δ n)-travel G F.s F.o 0) + 2*π*n =
        lap δ n + F.ω*(F.co.arrival (lap δ n)-travel G F.s F.o 0) by unfold lap; ring]
    exact c
  · rw [show δ + F.ω*(F.counter.arrival (lap (2*π-δ) n)-travel G F.s F.o 0) - 2*π*(n+1 : ℝ) =
        -lap (2*π-δ) n + - -F.ω*(F.counter.arrival (lap (2*π-δ) n)-travel G F.s F.o 0) by
          unfold lap; ring]
    exact d

end Optics.Flash
end
end Theory.EventGeometry.Spherical
