import math.LightFrontConjugation
import math.LightFrontFourier
import math.LightFrontStandard

/-!
# Transverse position representation

The Fourier transform in two transverse coordinates commutes with
longitudinal boosts and null translations. It converts complex conjugation
in the position representation to the reflected conjugation of wedge
packets in the momentum representation.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

abbrev K := Waves Plane
abbrev Longitudinal := Waves ℝ

scoped instance finiteExponent : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

def reflectPlane : K →ₗᵢ[ℂ] K :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

theorem plane_ae (x : K) : ⇑(reflectPlane x) =ᵐ[volume] fun y => x (-y) :=
  Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg volume)

theorem reflect_tensor (a b : Longitudinal) :
    reflectPlane (tensor a b) = tensor (parity a) (parity b) := by
  apply Lp.ext
  filter_upwards [plane_ae (tensor a b),
    (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving.ae (tensor_ae a b),
    tensor_ae (parity a) (parity b),first_ae (Y:=ℝ) (parity_ae a),
    second_ae (X:=ℝ) (parity_ae b)] with p i j k u v
  rw [i,j,k,u,v]
  rfl

theorem mirror_tensor (a : Longitudinal) (b : K) :
    mirror (tensor a b) = tensor a (reflectPlane b) := by
  apply Lp.ext
  filter_upwards [mirror_ae (tensor a b),reverse_preserve.quasiMeasurePreserving.ae (tensor_ae a b),
    tensor_ae a (reflectPlane b),second_ae (X:=ℝ) (plane_ae b)] with p i j k u
  rw [i,j,k,u]
  rfl

def longitudinalBoost (t : ℝ) : Longitudinal →ₗᵢ[ℂ] Longitudinal :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left volume (-π*t/2))

theorem U_tensor (t : ℝ) (a : Longitudinal) (b : K) :
    U t (tensor a b) = tensor (longitudinalBoost t a) b := by
  have e : ⇑(longitudinalBoost t a) =ᵐ[volume] fun s => a (-π*t/2+s) :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_left volume (-π*t/2))
  apply Lp.ext
  filter_upwards [U_ae t (tensor a b),(shift_preserve t).quasiMeasurePreserving.ae (tensor_ae a b),
    tensor_ae (longitudinalBoost t a) b,first_ae (Y:=Plane) e] with p i j k u
  rw [i,j,k,u]
  rfl

def longitudinalPhase (r : ℝ) : Longitudinal ≃ₗᵢ[ℂ] Longitudinal :=
  rotate (momentum_meas.mul_const r)

theorem along_tensor (r : ℝ) (a : Longitudinal) (b : K) :
    along r (tensor a b) = tensor (longitudinalPhase r a) b := by
  apply Lp.ext
  filter_upwards [along_ae r (tensor a b),tensor_ae a b,tensor_ae (longitudinalPhase r a) b,
    first_ae (Y:=Plane) (rotate_ae (momentum_meas.mul_const r) a)] with p i j k u
  rw [i,j,k]
  change _ = rotate (momentum_meas.mul_const r) a p.1 * _
  rw [u,mul_assoc]

end
end Theory.LightFront
