import math.ClosedImage
import math.TracelessSector

/-!
# A unitary on the two completed oscillator sectors

Each space is a closed subspace of an independently weighted occupation
space. The filled determinant is normalized by its own Fock norm. No
inner product on either side is defined by transporting the other.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock ClosedImage
open scoped InnerProductSpace

variable {n : ℕ}

def matrixIn (n : ℕ) : singlets n →ₗ[ℂ] Hilbert (Entry n) :=
  embed.comp (singlets n).val.toLinearMap

def unitFactor (n : ℕ) : ℂ := ↑(‖embed (sea n)‖⁻¹ : ℝ)

theorem unitFactor_ne (n : ℕ) : unitFactor n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (sea_vector_ne n)))

def particleIn (n : ℕ) : relative n →ₗ[ℂ] Hilbert (Fin n) :=
  unitFactor n • (embed.comp (relative n).subtype)

abbrev MatrixSpace (n : ℕ) := ↥(space (matrixIn n))
abbrev ParticleSpace (n : ℕ) := ↥(space (particleIn n))

def matrixVector (n : ℕ) : singlets n →ₗ[ℂ] MatrixSpace n := put (matrixIn n)
def particleVector (n : ℕ) : relative n →ₗ[ℂ] ParticleSpace n := put (particleIn n)

theorem matrix_dense (n : ℕ) : DenseRange (matrixVector n) := dense (matrixIn n)
theorem particle_dense (n : ℕ) : DenseRange (particleVector n) := dense (particleIn n)

theorem matrix_injective (n : ℕ) : Function.Injective (matrixVector n) :=
  fun _ _ h => Subtype.ext (CompletedFock.injective (congrArg Subtype.val h))

theorem particle_injective (n : ℕ) : Function.Injective (particleVector n) := by
  intro p q h
  have e : unitFactor n • embed p.val = unitFactor n • embed q.val := congrArg Subtype.val h
  exact Subtype.ext (CompletedFock.injective (smul_right_injective _ (unitFactor_ne n) e))

def empty (n : ℕ) : MatrixSpace n := matrixVector n 1
def filled (n : ℕ) : ParticleSpace n := particleVector n ⟨sea n, sea_mem n⟩

theorem inner_empty (f : singlets n) :
    ⟪empty n, matrixVector n f⟫_ℂ = constantCoeff f.val := vacuum f.val

theorem norm_empty (n : ℕ) : ‖empty n‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  change Real.sqrt (⟪empty n, matrixVector n 1⟫_ℂ).re = 1
  rw [inner_empty]
  simp

theorem normalized_inner (f g : singlets n) :
    ⟪matrixIn n f,matrixIn n g⟫_ℂ =
      ⟪particleIn n (correspondence n f),particleIn n (correspondence n g)⟫_ℂ := by
  change ⟪embed f.val,embed g.val⟫_ℂ =
    ⟪unitFactor n • embed (radial f.val), unitFactor n • embed (radial g.val)⟫_ℂ
  rw [inner_smul_left, inner_smul_right,
    radial_inner (singlet_invariant f.property) (singlet_invariant g.property),
    inner_self_eq_norm_sq_to_K, unitFactor, Complex.conj_ofReal, Complex.ofReal_inv]
  have h := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sea_vector_ne n))
  field_simp
  rfl

theorem unitary_exists (n : ℕ) :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n,
      ∀ f, U (matrixVector n f) = particleVector n (correspondence n f) :=
  ClosedImage.lift _ _ _ normalized_inner

def unitary (n : ℕ) : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n := (unitary_exists n).exists.choose

theorem unitary_apply (f : singlets n) :
    unitary n (matrixVector n f) = particleVector n (correspondence n f) :=
  (unitary_exists n).exists.choose_spec f

theorem vacuum_map (n : ℕ) : unitary n (empty n) = filled n := by
  rw [empty, unitary_apply, filled]
  apply congrArg (particleVector n)
  exact Subtype.ext (show radial (1 : Poly (Entry n)) = sea n by simp [radial])

theorem norm_filled (n : ℕ) : ‖filled n‖ = 1 := by
  rw [← vacuum_map, LinearIsometryEquiv.norm_map, norm_empty]

end
end Theory.MatrixOscillator
