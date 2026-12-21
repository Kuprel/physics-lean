import checks.CheckBoostFrame

/-!
# Transforming the joint energy and momentum distribution

Conjugate each spacetime translation by an actual Wightman boost.
The diagonal laws are determined by their characteristic functions.
The negative sign on states comes from the Euclidean dual pairing.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis

theorem commute (T : Hierarchy C) (s : ℝ) (x : Spacetime) :
    let A := T.theory.poincare
    A.pureTranslation x * move T (-s) = move T (-s) * A.pureTranslation (B s x) := by
  let A := T.theory.poincare
  apply A.coordinates.injective
  have e : A.coordinates (move T (-s)) = (lorentz (-s),0) := A.coordinates.apply_symm_apply _
  apply Prod.ext
  · apply Subtype.ext
    rw [(A.productCoordinates _ _).1,(A.productCoordinates _ _).1,
      (A.translationCoordinates _).1,(A.translationCoordinates _).1,one_mul,mul_one]
  rw [(A.productCoordinates _ _).2,(A.productCoordinates _ _).2,e,
    (A.translationCoordinates _).2,(A.translationCoordinates _).2]
  simp only [map_zero,zero_add,add_zero]
  change x = (B (-s) * B s) x
  rw [← B_add,neg_add_cancel,B_zero]
  rfl

theorem conjugate (T : Hierarchy C) (s : ℝ) (x : Spacetime) (v : T.H.carrier) :
    T.theory.translations.operator x (U T (-s) v) =
    U T (-s) (T.theory.translations.operator (B s x) v) := by
  rw [← T.theory.translationCompatibility,← T.theory.translationCompatibility,U,
    ← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
    ← T.theory.poincare.composition,← T.theory.poincare.composition,commute]

theorem diagonal (h : T.Reconstructed) (s : ℝ) (v : T.H.carrier) :
    T.theory.energyMomentum.diagonal (U T (-s) v) =
    (T.theory.energyMomentum.diagonal v).map (B s) := by
  apply Measure.ext_of_charFun
  funext x
  rw [h.axioms.w0.spectralRepresentation,conjugate,inner_U,
    ← h.axioms.w0.spectralRepresentation,charFun_apply,charFun_apply,
    integral_map (B s).continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [inner_shift]

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.commute
#print axioms WilsonPublicCheck.Motion.conjugate
#print axioms WilsonPublicCheck.Motion.diagonal
