import math.EventCriticalLimit
import math.EventAxisStream

/-!
# Summing the missing phases of a single flash

Record the first gap from the radial front, then each consecutive
gap in the direction opposite the orbit. Normalize by the limiting
phase per turn. The cumulative deficit tends to a radial integral.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics

def deficit (p : Pairs) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (2*π-turn p i/fraction p)
def total (p : Pairs) := limUnder atTop (deficit p)

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem partial_sum (n : ℕ) :
    deficit p n = √(G.A G.p)*U.interceptAt F (U.ray F (lap 0 n)) := by
  have e := (U.counter F).solves (lap_nonneg le_rfl n)
  change U.bend F (U.ray F (lap 0 n)) - -F.ω *
    ((U.counter F).arrival (lap 0 n)-U.duration F 0) = lap 0 n at e
  have k : ∑ i ∈ Finset.range n, turn p i =
      F.ω*((U.counter F).arrival (lap 0 n)-U.duration F 0) := by
    simp_rw [fun i => (h.reads i).1]
    rw [← Finset.mul_sum,Receiver.sum_gaps,show (U.counter F).arrival 0 = U.duration F 0 by
      rw [Receiver.arrival,Receiver.impact_zero]; rfl]
  have w := F.omega_pos
  have a := sqrt_pos.mpr (G.rising _ G.hp.le)
  rw [deficit,Finset.sum_sub_distrib,← Finset.sum_div,k,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,h.ratio,rate,Factor.interceptAt,Optics.limit]
  change _ = √(G.A G.p)*((√(G.A G.p))⁻¹*U.bend F (U.ray F (lap 0 n)) -
    ((U.counter F).arrival (lap 0 n)-U.duration F 0))
  rw [sub_eq_iff_eq_add.mp e]
  rw [lap]
  field_simp
  ring

theorem deficit_limit :
    Tendsto (deficit p) atTop (𝓝 (√(G.A G.p)*U.action F (Optics.limit G))) := by
  have l : Tendsto (lap 0) atTop atTop := tendsto_atTop_add_const_left atTop 0
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  exact (((U.intercept_limit F).comp l).const_mul _).congr'
    (Eventually.of_forall fun n => (h.partial_sum n).symm)

theorem measured : total p = √(G.A G.p)*U.action F (Optics.limit G) :=
  h.deficit_limit.limUnder_eq

theorem strict : StrictMono (deficit p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have m : StrictMono (turn p) := by
    intro i j v
    rw [(h.reads i).1,(h.reads j).1]
    exact mul_lt_mul_of_pos_left ((U.counter F).gap_increases le_rfl v) F.omega_pos
  have b := (m (Nat.lt_succ_self n)).trans_le (m.monotone.ge_of_tendsto h.turn_limit _)
  rw [deficit,deficit,Finset.sum_range_succ,lt_add_iff_pos_right,sub_pos,h.ratio,
    div_lt_iff₀ (positive F),mul_comm]
  exact b

theorem under (n : ℕ) : deficit p n < total p := by
  rw [h.measured]
  exact (h.strict (Nat.lt_succ_self n)).trans_le
    (h.strict.monotone.ge_of_tendsto h.deficit_limit _)

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
