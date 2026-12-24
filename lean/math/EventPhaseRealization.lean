import math.EventDeficitWidth
import math.EventAxisAvailable
import math.EventOmittedPhase

/-!
# An analytic realization of the two-pair test

The only energy condition of the test is `Factor.small`. Here we use dominant energy
to prove that a known family of exact models triggers it. No
numerical ray tracing enters the proof.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics AxisSurvey

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

namespace Clocks.Target
variable (a : Target U F)
include a

theorem relative_speed : 3.16 < spinRatio F ∧ spinRatio F < 3.17 := by
  have v : 0 < spinRatio F := lt_trans one_pos (faster F)
  have t : spinRatio F ^ 2 = 10 := by
    rw [spinRatio,Flash.ω,div_pow,sq_sqrt (G.rising _ G.hp.le).le,
      sq_sqrt (G.rising _ (G.hp.trans F.above).le).le,a.peak,
      mul_div_cancel_right₀ _ (G.rising _ (G.hp.trans F.above).le).ne']
  constructor <;> nlinarith only [t,v]

theorem budget (b : 6 ≤ F.s) : U.budget F ≤ 28/15 := by
  have k : F.width ≤ 7/60 := by
    rw [Flash.width,a.receiver]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6) b]
  have m : Optics.limit G*U.weight F.o ≤ 16 := by
    have h := U.at_receiver F
    have w : U.D F.o*G.A G.p = 401/102400 := by
      rw [a.peak]
      linarith only [a.scale]
    rw [Optics.limit,Factor.weight,Factor.root,← mul_inv,← sqrt_mul (G.rising _ G.hp.le).le,
      mul_comm (G.A G.p),w,← one_div,div_le_iff₀ (by positivity)]
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 401/102400 by norm_num),
      sqrt_nonneg (401/102400)]
  have e := mul_le_mul m k F.width_pos.le (by norm_num)
  exact (U.budget_width F a.energy).trans (e.trans (by norm_num))

theorem activated (b : 6 ≤ F.s) (h : Recorded p U F 0) :
    twoGaps p ∧ Normal.strength (p 0) ≤ 0.001 := by
  obtain ⟨l,u⟩ := a.relative_speed
  have c : deficit p 1 < 28/15 := (h.under 1).trans_le (by
    rw [h.measured]; exact a.budget b)
  have y : π/3 ≤ turn p 0 := by
    rw [h.partial_eq,Nat.cast_one,mul_sub,mul_one,mul_left_comm (2*π),turns,
      Finset.sum_range_one,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)] at c
    linarith only [c,mul_lt_mul_of_pos_right u (h.phase_pos 0),pi_gt_d4]
  have s : turn p 9 ≤ 0.482*π := by
    linarith only [h.below 9,mul_lt_mul_of_pos_right l (h.phase_pos 9),pi_pos]
  have d : 2*π-0 ∈ Icc (0:ℝ) (2*π) := by rw [sub_zero]; exact ⟨by positivity,le_rfl⟩
  have e : (180/7:ℝ)*F.width ≤ ((9:ℕ):ℝ) := by
    rw [Flash.width,a.receiver]
    push_cast
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) b]
  have m := (a.windows d e).2.2.1
  rw [U.phase_against,Factor.turnAgainst,sub_sub_cancel,← (h.reads 9).1] at m
  refine ⟨⟨y,m,s⟩,?_⟩
  rw [(h.reads 0).2.1,a.tide]
  norm_num

end Clocks.Target

namespace Halo

theorem sample : Clocks.Target factor pulse := by
  obtain ⟨_,_,u,_,k,m,v⟩ := parameters
  exact ⟨dominant,rfl,by rw [u,m]; norm_num,by rw [k,u]; norm_num,v⟩

theorem two_pairs :
    ∃ p, Recorded p factor pulse 0 ∧ twoGaps p ∧ Normal.strength (p 0) ≤ 0.001 := by
  have h := records factor pulse (factor.allows dominant pulse)
    (d:=0) ⟨le_rfl,by positivity⟩
  exact ⟨_,h,sample.activated le_rfl h⟩

end Halo
end
end Theory.EventGeometry.Spherical.Radial
