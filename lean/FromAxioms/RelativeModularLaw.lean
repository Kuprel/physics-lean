import FromAxioms.ResolventMoment
import FromAxioms.FourierMoment
import FromAxioms.ModularSpectralPair

/-!
# Modular spectral laws without a finite entropy hypothesis

A relative modular logarithm need not have a first moment on the
vector. Its negative exponential is integrable from the Tomita form
norm. From the two scalar spectral representations we recover the
first moment either from the graph or from a weak derivative.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Motion H} {M : VonNeumannAlgebra H} {a x : H} {W : ℝ → UnitaryOp H}
    {t e : ℝ}

def FiniteAt (M : VonNeumannAlgebra H) (a x : H) : Prop :=
  Integrable (density M.toStarSubalgebra a x) spectralMeasure

structure SpectralLaw (M : VonNeumannAlgebra H) (a x : H) (W : ℝ → UnitaryOp H) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  form : Integrable (fun p => exp (-p)) ν
  resolvent : ∀ r : Param, density M.toStarSubalgebra a x r = ∫ p, gap p r ∂ν
  re : ∀ t, (amp (W t) x).re = ∫ p, cos (p*t) ∂ν
  im : ∀ t, (amp (W t) x).im = ∫ p, sin (p*t) ∂ν

def SpectralLaw.logLaw (l : SpectralLaw M a x W) (i : FiniteAt M a x) : LogLaw M a x W := by
  let := l.finite
  unfold FiniteAt at i
  rw [funext l.resolvent] at i
  exact ⟨l.ν,l.finite,gap_moment l.form i,l.resolvent,l.re,l.im⟩

theorem SpectralLaw.of_energy (l : SpectralLaw M a x W) (d : Energy W x e) :
    FiniteAt M a x := by
  let := l.finite
  have h : HasDerivAt (sineTransform l.ν) e 0 := by
    unfold sineTransform
    simpa only [l.im] using! d.im
  unfold FiniteAt
  rw [funext l.resolvent]
  exact (gap_expectation (moment_of_fourier l.form h)).1

/-- Local unitary extensions of the complementary cocycles. -/
structure Factors (A : Motion H) (M : VonNeumannAlgebra H) (a x : H) (t : ℝ) where
  U : ℝ → UnitaryOp H
  V : ℝ → UnitaryOp H
  localU : ∀ s, actsIn (U s) M.commutant
  localV : ∀ s, actsIn (V s) M
  right : SpectralLaw M a x (fun s => U (-s))
  left : SpectralLaw M.commutant a x V
  startU : U 0 x = x
  startV : V 0 x = x
  product : ∀ s, A.about t s x = U s (V s x)

def Factors.split (p : Factors A M a x t) (r : FiniteAt M a x) (l : FiniteAt M.commutant a x) :
    Split A M a x t :=
  ⟨p.U,p.V,p.right.logLaw r,p.left.logLaw l,p.startU,p.startV,p.product⟩

omit [CompleteSpace H] in
theorem reverse_energy (d : Energy W x e) : Energy (fun s => W (-s)) x (-e) := by
  simpa only [mul_neg_one] using! d.time (f:=fun s => -s) (neg_zero) (hasDerivAt_id' (0:ℝ)).neg

omit [CompleteSpace H] in
theorem inverse_energy (d : Energy W x e) : Energy (fun s => (W s).symm) x (-e) := by
  have h (s : ℝ) : amp (W s).symm x = star (amp (W s) x) := by
    rw [amp,amp,← LinearIsometryEquiv.inner_map_eq_flip,← inner_conj_symm]
    rfl
  constructor
  · simpa only [h,Complex.star_def,Complex.conj_re] using! d.re
  simpa only [h,Complex.star_def,Complex.conj_im,Pi.neg_def] using! d.im.neg

theorem Factors.vacuum (p : Factors A M a x t) (r : FiniteAt M a x)
    (l : FiniteAt M.commutant a x) : ∃ k, Energy (A.about t) x k :=
  ⟨_,(p.split r l).cocycles.moment⟩

theorem Factors.complete_left (p : Factors A M a x t) (r : FiniteAt M a x)
    (d : Energy (A.about t) x e) : FiniteAt M.commutant a x := by
  have u : Energy p.U x (-(relative M a x)) := by
    simpa only [neg_neg] using! reverse_energy (p.right.logLaw r).energy
  refine p.left.of_energy ((inverse_energy u).product d ?_ ?_ ?_)
  · rw [LinearIsometryEquiv.symm_apply_eq,p.startU]
  · rw [p.product,p.startV,p.startU]
  intro s
  rw [p.product,LinearIsometryEquiv.symm_apply_apply]

theorem Factors.complete_right (p : Factors A M a x t) (l : FiniteAt M.commutant a x)
    (d : Energy (A.about t) x e) : FiniteAt M a x := by
  have u := (inverse_energy (p.left.logLaw l).energy).product d (W:=p.U)
    (by rw [LinearIsometryEquiv.symm_apply_eq,p.startV])
    (by rw [p.product,p.startV,p.startU]) (fun s => by
      rw [p.product,(p.localU s).commutes (p.localV s) x,LinearIsometryEquiv.symm_apply_apply])
  exact p.right.of_energy (reverse_energy u)

end
end FromAxioms.RelativeGraph
