import math.EventFiniteHalo
import physics.EventThreeReceivers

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

theorem receiver1 (a : 6 ≤ F.s) (o : F.o = 19.5) :
    one.seen Halo.factor F := by
  apply produces (u:=0.294) a (by norm_num)
  · rw [o]
    norm_num
  · rw [o]
    norm_num [Reading.trigger,one,Halo.a,Halo.f]

theorem receiver2 (a : 6 ≤ F.s) (o : F.o = 20) :
    two.seen Halo.factor F := by
  apply produces (u:=0.2972) a (by norm_num)
  · rw [o]
    norm_num
  · rw [o]
    norm_num [Reading.trigger,two,Halo.a,Halo.f]

theorem receiver3 (a : 6 ≤ F.s) (o : F.o = 20.5) :
    three.seen Halo.factor F := by
  apply produces (u:=0.3003) a (by norm_num)
  · rw [o]
    norm_num
  · rw [o]
    norm_num [Reading.trigger,three,Halo.a,Halo.f]

theorem realized :
    ∃ A B C : Flash model, one.seen Halo.factor A ∧ two.seen Halo.factor B ∧ three.seen Halo.factor C ∧
      A.s = B.s ∧ B.s = C.s ∧ A.o = 19.5 ∧ B.o = 20 ∧ C.o = 20.5 := by
  let A : Flash model := ⟨6,19.5,pulse.inner,pulse.below,by norm_num [model]⟩
  let C : Flash model := ⟨6,20.5,pulse.inner,pulse.below,by norm_num [model]⟩
  exact ⟨A,pulse,C,receiver1 le_rfl rfl,receiver2 le_rfl rfl,receiver3 le_rfl rfl,
    rfl,rfl,rfl,rfl,rfl⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse.Example
