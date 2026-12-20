import math.EventGatePair
import math.EventRadialResponse

/-!
# One normal axis at one angular setting

Record two comparisons per consecutive interval, in order, using
only light traveling against the orbital motion. Each reading
reveals a phase on the first half-period. Directions in the
orbital plane can be chosen independently for every gate.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics JacobiEvolution.Coupled

abbrev Pairs := ℕ → Normal.PairRead

def turn (p : Pairs) (n : ℕ) := Normal.phase (p n)
def fraction (p : Pairs) := limUnder atTop (turn p)/(2*π)
def relative (p : Pairs) := (1/fraction p-1)^2
def label (p : Pairs) := 1 / Normal.strength (p 0)
def offset (p q : Pairs) :=
  limUnder atTop (fun n : ℕ => ∑ i ∈ Finset.range n, (turn p i-turn q i))

variable {G : Exterior} {U : Factor G} {F : Flash G} {d : ℝ} {p q : Pairs}

def rate (F : Flash G) := F.ω/(√(G.A G.p)+F.ω)

theorem positive (F : Flash G) : 0 < rate F :=
  div_pos F.omega_pos (add_pos (sqrt_pos.mpr (G.rising _ G.hp.le)) F.omega_pos)

theorem unit (F : Flash G) : rate F < 1 := by
  have w := sqrt_pos.mpr (G.rising _ G.hp.le)
  rw [rate,div_lt_one (add_pos w F.omega_pos)]
  linarith only [w]

structure Recorded (p : Pairs) (U : Factor G) (F : Flash G) (d : ℝ) : Prop where
  small : U.small F
  angle : d ∈ Icc (0:ℝ) (2*π)
  data : ∀ n, ∃ Q : Mat, Normal.Aligned Q ∧ p n = U.counterPair F small Q (2*π-d) n

namespace Recorded
variable (h : Recorded p U F d)
include h

theorem reads (n : ℕ) :
    turn p n = F.ω*(U.counter F).gap d n ∧ Normal.strength (p n) = F.orbit.vertical ∧
      Normal.duration (p n) = U.against F (2*π-d) n := by
  obtain ⟨Q,o,k⟩ := h.data n
  have a : 2*π-d ∈ Icc (0:ℝ) (2*π) := ⟨sub_nonneg.mpr h.angle.2,sub_le_self _ h.angle.1⟩
  have w := U.counter_read F h.small o a n
  dsimp only at w
  rw [sub_sub_cancel] at w
  rw [turn,k]
  exact w

theorem turn_limit : Tendsto (turn p) atTop (𝓝 (rate F*(2*π))) := by
  have l := ((U.counter F).gap_limit d).const_mul F.ω
  have e : F.ω * (2*π/(√(G.A G.p)-(U.counter F).Ω)) = rate F*(2*π) := by
    change F.ω * (2*π/(√(G.A G.p)- -F.ω)) = _
    rw [sub_neg_eq_add,rate]
    ring
  rw [e] at l
  exact l.congr' (Eventually.of_forall fun n => (h.reads n).1.symm)

theorem ratio : fraction p = rate F := by
  rw [fraction,h.turn_limit.limUnder_eq,mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)]

theorem scale : relative p = G.A G.p/G.A F.x := by
  have a := F.omega_pos
  have y := G.rising _ G.hp.le
  rw [relative,h.ratio,rate,one_div,inv_div,
    show (√(G.A G.p)+F.ω)/F.ω-1 = √(G.A G.p)/F.ω by field_simp; ring,
    div_pow,sq_sqrt y.le,Flash.ω,sq_sqrt (G.rising _ (G.hp.trans F.above).le).le]

theorem tag : label p = G.Q F.x/G.A F.x := by
  rw [label,(h.reads 0).2.1,Flash.orbit,Site.vertical,G.site_q,one_div,inv_div]
  rfl

theorem difference (k : Recorded q U F 0) (a : 0 < d) :
    offset p q = rate F*d-F.ω*U.waitTime F d := by
  have m := ((U.counter F).shift_limit a).const_mul F.ω
  have e : F.ω*(d/(√(G.A G.p)-(U.counter F).Ω)-
      ((U.counter F).arrival d-(U.counter F).duration 0)) =
      rate F*d-F.ω*U.waitTime F d := by
    change F.ω*(d/(√(G.A G.p)- -F.ω)-U.waitTime F d) = _
    rw [sub_neg_eq_add,rate]
    ring
  rw [e] at m
  unfold offset
  apply Tendsto.limUnder_eq
  apply m.congr'
  filter_upwards with n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h.reads i).1,(k.reads i).1,mul_sub]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
