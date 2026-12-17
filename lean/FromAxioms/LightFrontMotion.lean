import FromAxioms.LightFrontCut

/-!
# Motion of the specified transverse region

A step of the cut multiplies a one-particle wave function by the
corresponding phase precisely on that region. It advances the first
channel by the given affine distance and leaves the second fixed.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

namespace Cut

def boostAt (C : Cut) (s : ℝ) : One →ₗᵢ[ℂ] One :=
  C.T.toLinearIsometry.comp ((U (2*s)).comp C.T.symm.toLinearIsometry)

theorem boostAt_apply (C : Cut) (s : ℝ) (x : One) :
    C.boostAt s x = C.T (U (2*s) (C.T.symm x)) := rfl

theorem commute (C D : Cut) (x : One) : C.T (D.T x) = D.T (C.T x) := by
  apply Lp.ext
  filter_upwards [C.T_ae (D.T x),D.T_ae x,D.T_ae (C.T x),C.T_ae x] with p a b c d
  rw [a,b,c,d,mul_left_comm]

end Cut

namespace Region

variable (B : Region) (C : Cut)

def step (r : ℝ) : Cut :=
  ⟨B.carrier.indicator (fun _ => r),measurable_const.indicator B.measurable⟩

def moveBy (r : ℝ) := C.plus (B.step r)

theorem height (r : ℝ) (y : Plane) :
    (B.moveBy C r).height y = C.height y + B.carrier.indicator (fun _ => r) y := rfl

theorem step_inverse (r : ℝ) (x : One) :
    (B.step (-r)).T x = (B.step r).T.symm x := by
  rw [← Cut.T_neg]
  apply Lp.ext
  filter_upwards [(B.step (-r)).T_ae x,(B.step r).negative.T_ae x] with p a b
  rw [a,b]
  by_cases h : p.2 ∈ B.carrier <;> simp [Cut.negative,step,h]

theorem on_here (r : ℝ) (x : One) :
    (B.step r).T (B.here.extend x) = B.here.extend (along r x) := by
  rw [← B.here.extend_along]
  refine CyclicIsometry.determine tensor_total
    (A:=(B.step r).T.toLinearIsometry.comp B.here.extend)
    (B:=(along r).toLinearIsometry.comp B.here.extend) (fun i => ?_) x
  change (B.step r).T (B.here.extend (tensor i.1 i.2)) = along r (B.here.extend _)
  rw [Channel.extend_tensor]
  apply Lp.ext
  filter_upwards [(B.step r).T_ae (tensor i.1 (B.here.R i.2)),
    along_ae r (tensor i.1 (B.here.R i.2)),tensor_ae i.1 (B.here.R i.2),
    second_ae (X:=ℝ) (B.here.support i.2)] with p a b c d
  rw [a,b,c]
  by_cases h : p.2 ∈ B.carrier
  · simp only [step,indicator_of_mem h]
  rw [d h,mul_zero,mul_zero,mul_zero]

theorem on_there (r : ℝ) (x : One) : (B.step r).T (B.there.extend x) = B.there.extend x := by
  refine CyclicIsometry.determine tensor_total
    (A:=(B.step r).T.toLinearIsometry.comp B.there.extend)
    (B:=B.there.extend) (fun i => ?_) x
  change (B.step r).T (B.there.extend (tensor i.1 i.2)) = B.there.extend _
  rw [Channel.extend_tensor]
  apply Lp.ext
  filter_upwards [(B.step r).T_ae (tensor i.1 (B.there.R i.2)),
    tensor_ae i.1 (B.there.R i.2),second_ae (X:=ℝ) (B.there.support i.2)]
    with p a b d
  rw [a,b]
  by_cases h : p.2 ∈ B.carrier
  · rw [d (notMem_compl_iff.mpr h),mul_zero,mul_zero]
  simp [step,h,unit]

theorem moved_T (r : ℝ) (x : One) : (B.moveBy C r).T x = (B.step r).T (C.T x) := by
  rw [moveBy,Cut.T_add,Cut.commute]

theorem moved_pair (m r : ℝ) (f : Test × Test) :
    (B.step r).T (B.pair C m f) = B.pair (B.moveBy C r) m f := by
  rw [pair,pair,moved_T]

theorem forward (m : ℝ) (r : ℝ≥0) (f g : Test) :
    (B.step r).T (B.pair C m (f,g)) = B.pair C m (NullWedge.advance r f,g) := by
  simp only [pair,combine]
  rw [Cut.commute,map_add,on_here,on_there,ψ_advance]

theorem boosted (m t : ℝ) (f g : Test) : C.boostAt t (B.pair C m (f,g)) =
    B.pair C m (WedgeBoost.act (rapidity t) f,WedgeBoost.act (rapidity t) g) := by
  simp only [Cut.boostAt_apply,pair,C.T.symm_apply_apply,combine,map_add,
    Channel.extend_U,ψ_U]
  rw [show -π*(2*t) = rapidity t by unfold rapidity;ring]

theorem moved_boost (r s : ℝ) (x : One) :
    (B.moveBy C r).boostAt s x =
      (B.step r).T (C.boostAt s ((B.step (-r)).T x)) := by
  rw [Cut.boostAt_apply,Cut.boostAt_apply,moved_T,step_inverse]
  have e : (B.moveBy C r).T.symm x = C.T.symm ((B.step r).T.symm x) := by
    apply (B.moveBy C r).T.injective
    rw [LinearIsometryEquiv.apply_symm_apply,moved_T,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [e]

end Region

end
end FromAxioms.LightFront
