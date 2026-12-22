import math.CPTAction
import math.IsolatedMass

/-! # CPT preserves the full translation spectrum -/
namespace Theory.CPT
open MeasureTheory TranslationSpectrum
open scoped InnerProductSpace ContDiff
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Parameter := StrongDual ℝ Point
def shift (L : Parameter) : Point := fun i => L (Pi.single i 1)

def translate (L : Parameter) (a : Letter A) : Letter A :=
  (a.1,⟨fun x => a.2.val (x + (-shift L)),a.2.property.1.comp
    (contDiff_id.add contDiff_const),a.2.property.2.comp_homeomorph
      (Homeomorph.addRight (-shift L))⟩)

theorem translated (F : Fields A) (L : Parameter) (w : Word A) :
    F.mirror (w.map (translate L)) = (F.mirror w).map (translate (-L)) := by
  have e (p : Letter A) : F.adj (reflect (translate L p)) = translate (-L) (F.adj (reflect p)) := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    funext x
    change p.2.val (-x + -shift L) = p.2.val (-(x + -shift (-L)))
    rw [show shift (-L) = -shift L by rfl,neg_neg,neg_add]
  simp [Fields.mirror,Function.comp_def,e]

namespace Wightman
variable [CompleteSpace H] (W : Wightman F H)

variable (D : Data Point H)

def Translations : Prop :=
  ∀ L (w : Word A), D.T L (W.ket w) = W.ket (w.map (translate L))

end Wightman
end
end Theory.CPT
