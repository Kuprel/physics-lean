import math.LightFrontBase
import math.ScalarPlaneCut

/-!
# A light-front cut and its geometric product representation

A cut is a measurable height function on the transverse plane. Its real
subspace is the translate of the common zero-cut space by that height.
Orthogonal channels onto a region and its complement give a scalar
product representation with exactly this closure.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

structure Cut where
  height : Plane → ℝ
  measurable : Measurable height

namespace Cut

def origin : Cut := ⟨fun _ => 0,measurable_const⟩

def T (C : Cut) : One ≃ₗᵢ[ℂ] One :=
  rotate ((momentum_meas.comp measurable_fst).mul (C.measurable.comp measurable_snd))

theorem T_ae (C : Cut) (x : One) :
    ⇑(C.T x) =ᵐ[volume] fun p => unit (momentum p.1 * C.height p.2) * x p := rotate_ae _ _

@[simp] theorem origin_T (x : One) : origin.T x = x := by
  apply Lp.ext
  filter_upwards [origin.T_ae x] with p a
  rw [a]
  simp [origin,unit]

def plus (C D : Cut) : Cut := ⟨fun y => C.height y + D.height y,C.measurable.add D.measurable⟩

theorem T_add (C D : Cut) (x : One) : (C.plus D).T x = C.T (D.T x) := by
  apply Lp.ext
  filter_upwards [(C.plus D).T_ae x,C.T_ae (D.T x),D.T_ae x] with p a b c
  rw [a,b,c]
  simp only [plus,mul_add,unit_add,mul_assoc]

def negative (C : Cut) : Cut := ⟨fun y => -C.height y,C.measurable.neg⟩

theorem T_neg (C : Cut) (x : One) : C.negative.T x = C.T.symm x := by
  apply C.T.injective
  rw [← T_add,LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [(C.plus C.negative).T_ae x] with p a
  rw [a]
  simp [plus,negative,unit]

end Cut

structure Region where
  carrier : Set Plane
  measurable : MeasurableSet carrier
  inside : (interior carrier).Nonempty
  outside : (interior carrierᶜ).Nonempty

namespace Region

def here (B : Region) : Channel B.carrier := channel B.measurable B.inside
def there (B : Region) : Channel B.carrierᶜ := channel B.measurable.compl B.outside

def combine (B : Region) (x y : One) := B.here.extend x + B.there.extend y

theorem combine_inner (B : Region) (x y u v : One) :
    ⟪B.combine x y,B.combine u v⟫_ℂ = ⟪x,u⟫_ℂ + ⟪y,v⟫_ℂ := by
  have k : ⟪B.there.extend y,B.here.extend u⟫_ℂ = 0 := by
    rw [← inner_conj_symm,Channel.orthogonal,map_zero]
  simp only [combine,inner_add_left,inner_add_right,LinearIsometry.inner_map_map,
    Channel.orthogonal,k,zero_add,add_zero]

end Region

end
end Theory.LightFront
