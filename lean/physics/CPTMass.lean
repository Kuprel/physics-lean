import math.CPTMass
import physics.CPTAction

/-! # CPT preserves the full translation spectrum -/
namespace Theory.CPT
open MeasureTheory TranslationSpectrum
open scoped InnerProductSpace ContDiff
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Wightman
variable [CompleteSpace H] (W : Wightman F H)

theorem extend (U V : H ≃ₗᵢ[ℂ] H)
    (h : ∀ w, W.theta (U (W.ket w)) = V (W.theta (W.ket w))) (x : H) :
    W.theta (U x) = V (W.theta x) := by
  let T : Antiunitary H := ⟨W.theta.act ∘ U,W.theta.onto.comp U.surjective,
    fun x y => (W.theta.flip _ _).trans (U.inner_map_map y x)⟩
  let S : Antiunitary H := ⟨V ∘ W.theta.act,V.surjective.comp W.theta.onto,
    fun x y => (V.inner_map_map _ _).trans (W.theta.flip _ _)⟩
  exact T.determine W.cyclic S h x

variable (D : Data Point H)

theorem spacetime (h : W.Translations D) (L : Parameter) (x : H) :
    W.theta (D.T L x) = D.T (-L) (W.theta x) := by
  refine W.extend _ _ ?_ x
  intro w
  have e : F.scale (w.map (translate L)) = F.scale w := by
    simp [Fields.scale,wordPhase,Function.comp_def,translate]
  rw [h,W.on_words,W.on_words,image,image,e,translated,map_smul,h]

theorem momentum (h : W.Translations D) (x : H) : D.μ (W.theta x) = D.μ x := by
  apply Measure.ext_of_charFunDual
  funext L
  have e : D.T L (W.theta x) = W.theta (D.T (-L) x) := by
    rw [W.spacetime D h,neg_neg]
  rw [D.spectral,D.spectral,e,W.theta.flip,← (D.T L).inner_map_map (D.T (-L) x) x,
    ← D.add,add_neg_cancel,D.zero]

theorem mass (h : W.Translations D) (x : H) :
    IsolatedMass.masses (D.μ (W.theta x)) = IsolatedMass.masses (D.μ x) := by
  rw [W.momentum D h x]

end Wightman
end
end Theory.CPT
