import math.ThreeReturnClock

/-!
# Three returns of one rotating clock

With step in (0, π) and no collision at lag three, the first three
returns determine the exponent, radius parameter and step. The proof
allows different steps in the two fits. At two lags an exact collision
already occurs between exponents two and four.
-/
namespace Theory.ThreeReturns
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set
open scoped InnerProductSpace

variable {a b : Clock}

def first : Clock :=
  ⟨2,le_rfl,9,by norm_num, arccos (1/3),
    ⟨arccos_pos.mpr (by norm_num),arccos_lt_pi.mpr (by norm_num)⟩,
    by rw [cos_three_mul,cos_arccos (by norm_num) (by norm_num)]; norm_num⟩

def second : Clock :=
  ⟨4,by norm_num,2,by norm_num, π/2,
    ⟨by positivity,by linarith [pi_pos]⟩, by rw [cos_three_mul,cos_pi_div_two]; norm_num⟩

theorem collision :
    first.read 1 = 1/256 ∧ second.read 1 = 1/256 ∧
    first.read 2 = 1/6561 ∧ second.read 2 = 1/6561 ∧
    first.read 3 = (3/28)^4 ∧ second.read 3 = 1/256 := by
  norm_num [first,second,Clock.read,signal,cos_two_mul,cos_three_mul,cos_pi_div_two,
    cos_arccos (show (-1:ℝ) ≤ 1/3 by norm_num) (by norm_num)]

theorem solution : UnsolvedTargets.threeReturnClock := by
  constructor
  · intro a b i j k
    rw [rigidity i j k]
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := collision
  exact ⟨first,second,by decide,a.trans b.symm,c.trans d.symm,by rw [e,f]; norm_num⟩

end
end Theory.ThreeReturns
