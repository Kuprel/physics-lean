import FromAxioms.FourMomentum

/-!
# Free spacetime distributions and their point sources

The energy coordinate is first in a four-vector and last in the iterated
integral. The equivalence below preserves volume. Use the Fourier
convention exp(−2π i p·x), with the Lorentzian signs in the symbols,
so a momentum component on tests corresponds to (2π i)⁻¹ times a
derivative. Express the transposed differential operators by their
Fourier multipliers.
-/
namespace FromAxioms.SpacetimePropagators
noncomputable section
open ScalarDistribution EnergySlice MeasureTheory QEDScattering FourMomentum
open scoped SchwartzMap FourierTransform

abbrev Event := EuclideanSpace ℝ (Fin 4)
abbrev Test := 𝓢(Event, ℂ)

def split : Event ≃ᵐ Mom :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans MeasurableEquiv.prodComm

def coords : Event ≃L[ℝ] Mom :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := split.toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem normalized : MeasurePreserving split :=
  Measure.measurePreserving_swap.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 4)))

def transform : Test →L[ℂ] Joint :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords.symm).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem delta (f : Test) : (∫ z, transform f z) = f 0 := by
  have h := normalized.symm.integral_comp' ⇑(𝓕 f : Test)
  refine h.trans ?_
  have hf := congrArg (fun u : Test => u 0) (FourierTransform.fourierInv_fourier_eq (F := Test) f)
  change (𝓕⁻ (𝓕 f) : Test) 0 = f 0 at hf
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at hf
  simpa using hf

def dualOp (a : Mom → ℂ) : Test →L[ℂ] Test :=
  (FourierTransform.fourierInvCLM ℂ Test).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords).comp
      ((times a).comp transform))

theorem symbol (a : Mom → ℂ) (f : Test) :
    transform (dualOp a f) = times a (transform f) := by
  ext1 z
  simp [transform,dualOp,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

def kleinGordon (m : ℝ) := (scalar m).comp transform
def diracKernel (m : ℝ) (i j : Fin 4) := (spinor m i j).comp transform
def feynmanGauge (J : Four) (i : Fin 4) := (photon J i).comp transform

theorem klein_gordon (m : ℝ) (f : Test) :
    kleinGordon m (dualOp (kg m) f) = f 0 := by
  rw [kleinGordon,ContinuousLinearMap.comp_apply,symbol,scalar_contact,delta]

theorem dirac_source (m : ℝ) (i j : Fin 4) (f : Test) :
    (∑ a, diracKernel m a j (dualOp (op m i a) f)) = (1 : SpinMatrix) i j * f 0 := by
  simp only [diracKernel,ContinuousLinearMap.comp_apply,symbol,spinor_contact,delta]

theorem photon_source (J : Four) (i : Fin 4) (f : Test) :
    feynmanGauge J i (dualOp (kg 0) f) = (J i : ℂ) * f 0 := by
  rw [feynmanGauge,ContinuousLinearMap.comp_apply,symbol,photon_contact,delta]

end
end FromAxioms.SpacetimePropagators
