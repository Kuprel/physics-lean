import FromAxioms.ResolventLog
import FromAxioms.CocycleLocality

/-!
# Complementary modular derivatives from scalar spectral data

An individual relative modular operator gives a single log spectral
measure for both the resolvent of its inverse and its imaginary powers.
The two energy signs follow by integration and reversal of time.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a x : H} {W : ℝ → UnitaryOp H}

structure LogLaw (M : VonNeumannAlgebra H) (a x : H) (W : ℝ → UnitaryOp H) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  moment : Integrable (fun p => p) ν
  resolvent : ∀ r : Param, density M.toStarSubalgebra a x r = ∫ p, gap p r ∂ν
  re : ∀ t, (amp (W t) x).re = ∫ p, Real.cos (p*t) ∂ν
  im : ∀ t, (amp (W t) x).im = ∫ p, Real.sin (p*t) ∂ν

theorem LogLaw.integrable (l : LogLaw M a x W) :
    Integrable (density M.toStarSubalgebra a x) spectralMeasure := by
  let := l.finite
  rw [funext l.resolvent]
  exact (gap_expectation l.moment).1

theorem LogLaw.energy (l : LogLaw M a x W) : Energy W x (relative M a x) := by
  let := l.finite
  rw [relative,funext l.resolvent,(gap_expectation l.moment).2]
  exact Energy.spectral l.moment l.re l.im

variable {A : Motion H} {t : ℝ}

structure Split (A : Motion H) (M : VonNeumannAlgebra H) (a x : H) (t : ℝ) where
  U : ℝ → UnitaryOp H
  V : ℝ → UnitaryOp H
  right : LogLaw M a x (fun s => U (-s))
  left : LogLaw M.commutant a x V
  startU : U 0 x = x
  startV : V 0 x = x
  product : ∀ s, A.about t s x = U s (V s x)

def Split.cocycles (p : Split A M a x t) :
    A.Cocycles x t (relative M a x) (relative M.commutant a x) where
  U := p.U
  V := p.V
  right := by
    simpa only [neg_neg,mul_neg_one] using!
      p.right.energy.time (f:=fun s => -s) (neg_zero) (hasDerivAt_id' (0:ℝ)).neg
  left := p.left.energy
  startU := p.startU
  startV := p.startV
  product := p.product

end
end FromAxioms.RelativeGraph
