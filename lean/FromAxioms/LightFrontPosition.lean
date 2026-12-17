import FromAxioms.LightFrontConjugation
import FromAxioms.LightFrontFourier
import FromAxioms.LightFrontStandard

/-!
# Transverse position representation

The Fourier transform in two transverse coordinates commutes with
longitudinal boosts and null translations. It converts complex conjugation
in the position representation to the reflected conjugation of wedge
packets in the momentum representation.
-/
namespace FromAxioms.LightFront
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

def transverseFT : K ≃ₗᵢ[ℂ] K := liftUnitary angular angular

theorem transverse_real (x : K) :
    star (reflectPlane (transverseFT x)) = transverseFT (star x) := by
  refine conjugate_ext (reflectPlane.comp transverseFT.toLinearIsometry)
    transverseFT.toLinearIsometry (fun a b => ?_) x
  change star (reflectPlane (transverseFT (tensor a b))) = transverseFT _
  unfold transverseFT
  rw [liftUnitary_tensor,reflect_tensor,star_tensor,angular_real,angular_real,star_tensor,
    liftUnitary_tensor]

def FT : One ≃ₗᵢ[ℂ] One := liftUnitary (LinearIsometryEquiv.refl ℂ Longitudinal) transverseFT

theorem FT_tensor (a : Longitudinal) (b : K) :
    FT (tensor a b) = tensor a (transverseFT b) :=
  liftUnitary_tensor (LinearIsometryEquiv.refl ℂ Longitudinal) transverseFT a b

theorem mirror_tensor (a : Longitudinal) (b : K) :
    mirror (tensor a b) = tensor a (reflectPlane b) := by
  apply Lp.ext
  filter_upwards [mirror_ae (tensor a b),reverse_preserve.quasiMeasurePreserving.ae (tensor_ae a b),
    tensor_ae a (reflectPlane b),second_ae (X:=ℝ) (plane_ae b)] with p i j k u
  rw [i,j,k,u]
  rfl

theorem FT_real (x : One) : J (FT x) = FT (star x) := by
  refine conjugate_ext (mirror.comp FT.toLinearIsometry) FT.toLinearIsometry
    (fun a b => ?_) x
  change star (mirror (FT (tensor a b))) = FT _
  rw [FT_tensor,mirror_tensor,star_tensor,transverse_real,star_tensor,FT_tensor]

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

theorem FT_U (t : ℝ) (x : One) : U t (FT x) = FT (U t x) := by
  refine CyclicIsometry.determine tensor_total (A:=(U t).comp FT.toLinearIsometry)
    (B:=FT.toLinearIsometry.comp (U t)) (fun i => ?_) x
  change U t (FT (tensor i.1 i.2)) = FT (U t _)
  rw [FT_tensor,U_tensor,U_tensor,FT_tensor]

theorem FT_along (r : ℝ) (x : One) : along r (FT x) = FT (along r x) := by
  refine CyclicIsometry.determine tensor_total
    (A:=(along r).toLinearIsometry.comp FT.toLinearIsometry)
    (B:=FT.toLinearIsometry.comp (along r).toLinearIsometry) (fun i => ?_) x
  change along r (FT (tensor i.1 i.2)) = FT (along r _)
  rw [FT_tensor,along_tensor,along_tensor,FT_tensor]

def ψ (m : ℝ) (f : Test) := FT.symm (ket m f)

theorem ψ_gram (m : ℝ) (f g : Test) : ⟪ψ m f,ψ m g⟫_ℂ = cov (LightFrontShell.spectrum m) f g := by
  rw [ψ,ψ,LinearIsometryEquiv.inner_map_map,gram]

theorem ψ_U (t m : ℝ) (f : Test) :
    U t (ψ m f) = ψ m (WedgeBoost.act (-π*t) f) := by
  apply FT.injective
  rw [← FT_U,ψ,ψ,FT.apply_symm_apply,FT.apply_symm_apply,U_ket]

theorem ψ_advance (m : ℝ) (r : ℝ≥0) (f : Test) :
    along r (ψ m f) = ψ m (NullWedge.advance r f) := by
  apply FT.injective
  rw [← FT_along,ψ,ψ,FT.apply_symm_apply,FT.apply_symm_apply,advance]

end
end FromAxioms.LightFront
