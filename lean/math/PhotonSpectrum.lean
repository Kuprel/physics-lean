import math.WickSpectrum
import math.PhotonTranslation

/-!
# Positive energy in the reconstructed free Maxwell field

Restrict one spacetime action to translations. The wave-packet
calculation propagates through all ordered vacuum words and their
Hilbert completion. Each timelike observer therefore has a nonnegative
Hamiltonian on its full operator domain.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame SpinPoincare MeasureTheory WightmanDomain TranslationAlgebra
  ConnectedSpectrum ConeSpectrum

abbrev ψ (f : realTests) := packet f
abbrev state := photonState photon
abbrev space := model photon

private theorem real_action (a : Ordinary) (f : realTests) : ordinaryAction a f.val ∈ realTests := by
  obtain ⟨g,rfl⟩ := onto a
  rw [ordinary_action]
  exact (frameTest covariant g f).property

scoped instance action : MulAction Ordinary realTests where
  smul a f := ⟨ordinaryAction a f.val,real_action a f⟩
  one_smul f := Subtype.ext (show ordinaryAction 1 f.val = f.val from by rw [map_one]; rfl)
  mul_smul a b f := Subtype.ext
    (show ordinaryAction (a*b) f.val = ordinaryAction a (ordinaryAction b f.val) from by
      rw [map_mul]; rfl)

theorem lift_test (g : Lifted) (f : realTests) : projection g • f = frameTest covariant g f :=
  Subtype.ext (show ordinaryAction (projection g) f.val = testAction g f.val from by
    rw [ordinary_action])

theorem invariant (g : Ordinary) (i j : realTests) :
    inner ℂ (ψ (g • i)) (ψ (g • j)) = inner ℂ (ψ i) (ψ j) := by
  obtain ⟨g,rfl⟩ := onto g
  rw [lift_test,lift_test]
  exact packet_invariant g i j

def spacetime : WightmanDomain.Motion space Ordinary :=
  Classical.choice (gaussian_symmetry ψ invariant)

def move := projection.comp shifts

scoped instance shiftAction : MulAction Shift realTests := MulAction.compHom _ move

def translation : WightmanDomain.Motion space Shift where
  U := spacetime.U.comp move
  acts g x := spacetime.acts (move g) x

theorem diagonal (g : Shift) (i j : realTests) :
    inner ℂ (ψ (g • i)) (ψ (g • j)) = inner ℂ (ψ i) (ψ j) := invariant (move g) i j

theorem cross (i j : realTests) :
    Supported (fun L => inner ℂ (ψ i) (ψ (Multiplicative.ofAdd L • j))) := by
  change Supported (fun L => inner ℂ (ψ i) (ψ (projection (shifts (.ofAdd L)) • j)))
  simp_rw [lift_test]
  exact packet_spectrum i j

theorem word_continuous (l r : List realTests) :
    Continuous (fun g : Shift => state.W (l ++ r.map (g • ·))) :=
  (gaussian_supported ψ diagonal cross l r).continuous.comp
    (show Continuous (@Multiplicative.toAdd Parameter) from continuous_id)

theorem distributional : WordReadings.distributional state :=
  gaussian_spectrum ψ diagonal cross

def evolution := translations translation word_continuous

theorem spectrum (x : space.F) :
    ∀ᵐ p ∂JointMomentum.law evolution x, p ∈ FutureSpectrum.cone :=
  spectrum_from_words translation word_continuous (WordReadings.word_support distributional) x

theorem positive_energy (v : Four) (hv : FutureSpectrum.Observer v) :
    SpectralEnergy.Positive evolution (FutureSpectrum.energy v) :=
  (FutureSpectrum.cone_iff evolution).mp spectrum v hv

end
end Theory.MaxwellReadings.Radiation
