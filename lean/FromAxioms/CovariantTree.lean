import FromAxioms.FourierDirac

/-!
# Tree Compton amplitude directly on the Fourier field algebra

Form the reduced interaction by subtracting the free Dirac differential
operator from the coupled one. Its Dyson series acts on finite Fourier
fields, where multiplication is convolution of their coefficients.
Intertwining with the momentum representation identifies the measured
mixed coefficient, without putting either ordering in the definition.
-/

namespace FromAxioms.CovariantTree
noncomputable section
open Matrix QEDScattering FourierDirac ComptonResponse TreeResponse
abbrev Op := Module.End ℂ SpinField

/-- Lift a momentum-space operator that preserves finite Fourier support. -/
def lift (B : Operator) (f : SpinField → SpinField)
    (hf : ∀ ψ, coefficients (f ψ) = B (coefficients ψ)) : Op where
  toFun := f
  map_add' u v := by
    apply (show Function.Injective coefficients from injective)
    simp only [hf, map_add]
  map_smul' c u := by
    apply (show Function.Injective coefficients from injective)
    simp only [hf, map_smul, RingHom.id_apply]

def interactionOp (m : ℝ) (q a : Four) : Op :=
  lift (perturb m q a) (coupling m (background q a)) (coupling_eq m q a)

def scale (f : Four → ℂ) (u : A) : A :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset u.coeff.support
    (fun r => f r * u.coeff r)
    (fun _ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)))

theorem scale_coeff (f : Four → ℂ) (u : A) (r : Four) :
    (scale f u).coeff r = f r * u.coeff r := rfl

/-- The free response preserves finite support. The amplitude uses it
only at the two intermediate momenta away from the mass shell. -/
def response (m : ℝ) (ψ : SpinField) : SpinField :=
  fun i => ∑ j, scale (fun p => (dirac m p)⁻¹ i j) (ψ j)

theorem response_eq (m : ℝ) (ψ : SpinField) :
    coefficients (response m ψ) = free m (coefficients ψ) := by
  funext r i
  change (∑ j, scale (fun p => (dirac m p)⁻¹ i j) (ψ j)).coeff r =
    ((dirac m r)⁻¹ *ᵥ spectrum ψ r) i
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rfl

def freeOp (m : ℝ) : Op := lift (free m) (response m) (response_eq m)

theorem second_order (m : ℝ) (k k' a b : Four) (ψ : SpinField) :
    coefficients
      (mixed (fun V => series V (freeOp m)) (interactionOp m k a) (interactionOp m (-k') b) ψ) =
    mixed (fun V => series V (free m)) (perturb m k a) (perturb m (-k') b)
      (coefficients ψ) := by
  rw [orderings _ (freeOp m) (fun V => solution V _),
    orderings _ (free m) (fun V => solution V _)]
  have hv (q a : Four) (φ : SpinField) :
      coefficients (interactionOp m q a φ) = perturb m q a (coefficients φ) :=
    coupling_eq m q a φ
  have hg (φ : SpinField) : coefficients (freeOp m φ) = free m (coefficients φ) :=
    response_eq m φ
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, hv, hg]

def amplitude (m : ℝ) (p k k' : Four) (u v : Spinor) (a b : Four) :=
  let ψ : SpinField := fun i => AddMonoidAlgebra.single p (u i)
  let T := mixed (fun V => series V (freeOp m)) (interactionOp m k a) (interactionOp m (-k') b)
  v ⬝ᵥ coefficients (T ψ) (p + k - k')

theorem tree_compton (m : ℝ) (p k k' : Four) (u v : Spinor)
    (hs : Soft.dot (p + k) (p + k) + m^2 ≠ 0)
    (ht : Soft.dot (p - k') (p - k') + m^2 ≠ 0) :
    PhysicalInputs.TreeCompton (amplitude m p k k' u v) m p k k' u v := by
  intro a b
  have hf : coefficients (fun i => AddMonoidAlgebra.single p (u i)) = incoming p u :=
    single_spectrum p u
  unfold amplitude
  dsimp only
  rw [second_order, hf]
  exact ComptonResponse.tree_compton m p k k' u v hs ht a b

end
end FromAxioms.CovariantTree
