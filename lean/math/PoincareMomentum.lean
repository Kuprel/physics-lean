import math.PoincarePaths
import math.MixedSpectrum

/-!
# The four-momentum operators on smooth vectors

Translate in the metric-dual direction of a momentum coordinate. The
infinitesimal generator in the character convention is i times the
observable. Differentiate the exact conjugation identity before taking
coordinates, so that the inverse in the transformation law is fixed.
-/
namespace Theory.PoincareDomain
open SpinFrame SpinPoincare SharpMass Matrix MixedSpectrum
open MomentumSpectrum (translate displacement)
open scoped Matrix.Norms.Operator InnerProductSpace
noncomputable section

def disp : StrongDual ℝ Four →ₗ[ℝ] Four where
  toFun := displacement
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' r L := by
    change Gauge.metric *ᵥ (r • fun i => L (Pi.single i 1)) = r • displacement L
    rw [Matrix.mulVec_smul]
    rfl

def direction : StrongDual ℝ Four →ₗ[ℝ] Ambient :=
  disp.prod 0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Action H} {x : H}

def observable (U : Action H) (L : StrongDual ℝ Four) (x : H) :=
  -Complex.I • d U (shift (disp L)) x

def momentum (U : Action H) (i : Fin 4) := observable U (coord i)

theorem stable (hx : x ∈ domain U) (L : StrongDual ℝ Four) :
    observable U L x ∈ domain U :=
  (domain U).smul_mem _ (invariant_derivative hx _)

theorem symmetric (hx : x ∈ domain U) {y : H} (hy : y ∈ domain U) (L : StrongDual ℝ Four) :
    ⟪observable U L x, y⟫_ℂ = ⟪x, observable U L y⟫_ℂ := by
  have hs := skew hx hy (shift (disp L))
  rw [observable,observable,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,
    eq_neg_of_add_eq_zero_left hs]
  ring

theorem rate (hx : x ∈ domain U) (L : StrongDual ℝ Four) :
    HasDerivAt (fun t : ℝ => U (translate (displacement (t • L))) x)
      (d U (shift (disp L)) x) 0 := by
  change HasDerivAt (fun t : ℝ => U (translate (disp (t • L))) x) _ _
  simp_rw [map_smul]
  exact derivative hx (shift (disp L))

theorem covariance (hx : x ∈ domain U) (g : Lifted) (L : StrongDual ℝ Four) :
    observable U L (U g x) = U g (observable U (L.comp (move g.linear)) x) := by
  let V := (U g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  rw [observable, observable, map_smul]
  apply congrArg (fun w => -Complex.I • w)
  apply (rate (invariant U hx g) L).unique
  apply (V.hasFDerivAt.comp_hasDerivAt 0 (rate hx (L.comp (move g.linear)))).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  have hc := congrArg (fun k => U k x) (SharpMass.commute g (t • L))
  simp only [map_mul] at hc
  exact hc.symm

theorem row (g : Lifted) (i : Fin 4) :
    (coord i).comp (move g.linear) = ∑ j, matrix g.linear i j • coord j := by
  ext p
  rw [ContinuousLinearMap.comp_apply, _root_.sum_apply]
  change (matrix g.linear *ᵥ p) i = ∑ j, matrix g.linear i j * p j
  rfl

theorem vector (hx : x ∈ domain U) (g : Lifted) (i : Fin 4) :
    momentum U i (U g x) = ∑ j, matrix g.linear i j • U g (momentum U j x) := by
  rw [momentum, covariance hx, row]
  obtain ⟨f,h⟩ := hx
  have he (L : StrongDual ℝ Four) :
      observable U L x = -Complex.I • fderiv ℝ f (point 1) (direction L) := by
    rw [observable, d, (h.rate _).deriv]
    rfl
  simp only [momentum,he,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.coe_smul, map_smul, ← Complex.coe_smul, smul_comm]

end
end Theory.PoincareDomain
