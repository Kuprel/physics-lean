import FromAxioms.TranslationMeasure
import FromAxioms.RegularFromPowers
import FromAxioms.PatchInclusion

/-!
# Locality of the relative powers suffices for the midpoint

The powers in this statement are constructed from graph projections.
The remaining modular condition concerns their implementation in the
two commuting algebras. It contains no integrals, differentiability,
state replacement, or energy hypotheses.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy ModularSpectrum
open scoped InnerProductSpace ClosedSubmodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : ℝ → VonNeumannAlgebra H} {A : Motion H} {a x : H} {t : ℝ}

structure LocalActions (A : Motion H) (N : ℝ → VonNeumannAlgebra H) (a x : H) (t : ℝ) where
  U : ℝ → UnitaryOp H
  V : ℝ → UnitaryOp H
  localU : ∀ s, actsIn (U s) (N t).commutant
  localV : ∀ s, actsIn (V s) (N t)
  right : ∀ s, U (-s) x = (powers (N t).toStarSubalgebra a x).U s x
  left : ∀ s, V s x = (powers (N t).commutant.toStarSubalgebra a x).U s x
  product : ∀ s, A.about t s x = U s (V s x)

def LocalActions.factors (p : LocalActions A N a x t) (c : Inclusion A N a) (hx : ‖x‖ = 1) :
    Factors A (N t) a x t where
  U := p.U
  V := p.V
  localU := p.localU
  localV := p.localV
  right := spectralLaw (c.cyc t) c.unit hx p.right
  left := spectralLaw (c.opp t) c.unit hx p.left
  startU := by simpa only [neg_zero,Stone.Flow.zero] using p.right 0
  startV := by rw [p.left,Stone.Flow.zero]
  product := p.product

def LocalPowers (A : Motion H) (N : ℝ → VonNeumannAlgebra H) (a : H) : Prop :=
  ∀ t x, ‖x‖ = 1 → Nonempty (LocalActions A N a x t)

end
end FromAxioms.RelativeGraph

namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CutEntropy RelativeGraph Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

def translationLaw (x : E) : TranslationLaw (motion V R P).Z x :=
  PositiveTranslation.law (shiftFlow (motion V R P) (continuous V P))
    (fun y => continuation V R P y y) x

theorem midpoint_of_local (x : States E) {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable ((graphs V R P).deficit x (-h)) spectralMeasure)
    (p : LocalPowers (motion V R P) (left V R P) (P.pair V.Ω R.Ω)) :
    2*(graphs V R P).entropy spectralMeasure x 0 ≤
      (graphs V R P).entropy spectralMeasure x (-h) + (graphs V R P).entropy spectralMeasure x h := by
  let c := inclusion V R P
  let F := boost (NullWedge.shifted V (-h)) R P
  have f (s : ℝ) : F.U s = (motion V R P).about (-h) s :=
    LinearIsometryEquiv.ext (boost_at V R P _ _)
  have fix (s : ℝ) : F.U s (P.pair V.Ω R.Ω) = P.pair V.Ω R.Ω := by
    rw [f,Motion.factor,fixed,c.fixed]
  exact midpoint_of_powers (fun t y hy => (p t y hy).some.factors c hy)
    c (translationLaw V R P) (continuous V P) (fixed V R P) x hh
    (backwards V R P _) F f fix (preserves_left (NullWedge.shifted V (-h)) R P) i

end
end FromAxioms.NullPatch
