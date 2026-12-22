import math.EventFiniteForecast
import math.EventHaloSurvey
import math.EventSparseTrigger
import math.EventAxisAvailable

/-!
# A realization with no fitted location or measured time

For each of the three stations the emitting radius may vary
independently throughout [6,8). Decimal tests are rational
inequalities. No sampled null integral enters the verification.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
noncomputable section
open Real Set Orbital Optics

open Halo

variable {F : Flash model} {u : ℝ}

theorem cost (F : Flash model) (a : 6 ≤ F.s) :
    missing Halo.factor F ≤ 16*(1/6-1/F.o)/(2*π) := by
  have d : 1 ≤ Halo.factor.D F.o := by
    change 1 ≤ 1+1/F.o^2
    exact le_add_of_nonneg_right (by positivity)
  have w : Halo.factor.weight F.o ≤ 1 := by
    rw [Factor.weight,Factor.root,← one_div,div_le_one (by
      exact sqrt_pos.mpr (zero_lt_one.trans_le d))]
    simpa using sqrt_le_sqrt d
  have m : Optics.limit model = 16 := by
    obtain ⟨_,_,_,_,v,_⟩ := parameters
    rw [Optics.limit,v]
    norm_num
  have k := Halo.factor.budget_width F Halo.dominant
  rw [m] at k
  have y : F.width ≤ 1/6-1/F.o :=
    sub_le_sub_right (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) a) _
  rw [missing]
  exact div_le_div_of_nonneg_right (k.trans
    (mul_le_mul (by linarith only [w]) y F.width_pos.le (by norm_num))) (by positivity)

theorem produces {r : Reading} (a : 6 ≤ F.s) (b : 0 < u)
    (e : 16*(1/6-1/F.o) ≤ u*(2*3.1415))
    (t : r.trigger ((1/256)/Halo.a F.o) (Halo.f F.o/Halo.a F.o-F.o^2) u) :
    r.seen Halo.factor F := by
  have k := records Halo.factor F (Halo.factor.allows Halo.dominant F) (d:=0) ⟨le_rfl,by positivity⟩
  refine ⟨_,k,realizes k ((cost F a).trans (show 16*(1/6-1/F.o)/(2*π) ≤ u from ?_)) ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    exact e.trans (mul_le_mul_of_nonneg_left (by linarith only [pi_gt_d4]) b.le)
  obtain ⟨_,_,_,_,v,_⟩ := parameters
  rw [spinRatio,Flash.ω,div_pow,sq_sqrt (model.rising _ model.hp.le).le,
    sq_sqrt (model.rising _ (model.hp.trans F.above).le).le,Exterior.label,v,Flash.x]
  change r.trigger ((1/256)/Halo.a (√(F.o^2)))
    (Halo.f (√(F.o^2))/Halo.a (√(F.o^2))-F.o^2) u
  rwa [sqrt_sq (radial_pos (F.inner.trans F.span)).le]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
