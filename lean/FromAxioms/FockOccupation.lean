import FromAxioms.ParticleWords
import FromAxioms.CompletedFock

/-!
# Finite-mode algebraic states in the exchange Hilbert spaces

Normalized monomials and increasing exterior products go to the
normalized sums over the corresponding permutation orbits. No weight
is needed in the exterior basis, since occupation is at most one.
-/
namespace FromAxioms.FockOccupation

open DiagonalEnergy ExchangeSpace ParticleWords QuantumField CompletedFock
noncomputable section

variable {M : Type*} [Fintype M]

section Bose

variable [DecidableEq M]

def polynomial : Fock M →ₗ[ℂ] sector M 1 :=
  (symmetric M).toLinearEquiv.toLinearMap.comp CompletedFock.embed

def normalized (s : M →₀ ℕ) : Fock M :=
  MvPolynomial.monomial s (↑(Real.sqrt (weight s)) : ℂ)⁻¹

theorem bosons_apply (s : M →₀ ℕ) :
    polynomial (normalized s) = vector (bosons M) s := by
  change symmetric M (embed (normalized s)) = _
  rw [normalized, monomial_ket, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos s)).ne'), boson_basis]

theorem polynomial_injective : Function.Injective (polynomial (M := M)) :=
  (symmetric M).injective.comp CompletedFock.injective

theorem polynomial_dense :
    Dense (LinearMap.range (polynomial (M := M)) : Set (sector M 1)) := by
  change DenseRange ((symmetric M) ∘ (CompletedFock.embed (M := M)))
  exact (symmetric M).surjective.denseRange.comp
    (show DenseRange (CompletedFock.embed (M := M)) from dense_particles) (symmetric M).continuous

end Bose

section Fermi

variable [LinearOrder M]

def exterior : FermiSpace M ≃ₗ[ℂ] sector M (-1) :=
  (Pi.basisFun ℂ M).ExteriorAlgebra.equiv
    (basis (fermions M)).toOrthonormalBasis.toBasis (Equiv.refl _)

theorem fermions_apply (s : Finset M) :
    exterior ((Pi.basisFun ℂ M).ExteriorAlgebra s) = vector (fermions M) s := by
  rw [exterior, Module.Basis.equiv_apply, Equiv.refl_apply, OrthonormalBasis.coe_toBasis,
    HilbertBasis.coe_toOrthonormalBasis, basis_apply]

theorem wedge (s : Finset M) :
    exterior (ExteriorAlgebra.ιMulti_family ℂ s.card (Pi.basisFun ℂ M)
      (Set.powersetCard.prodEquiv.symm s).2) = alternating M (ket s 1) := by
  rw [← ExteriorAlgebra.basis_apply, fermions_apply, fermion_basis]

end Fermi

end
end FromAxioms.FockOccupation
