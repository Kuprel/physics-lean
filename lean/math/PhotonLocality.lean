import math.PhotonExchange
import math.PhotonReconstruction

/-!
# Spacelike commutation for the free Maxwell field

The proof uses the Fourier maps themselves, without a separate support
or convergence hypothesis on a proposed causal wave response.
It applies to arbitrary Schwartz tests in spacetime and to every
finite-particle polynomial vector. The canonical model also has vacuum
unitaries acting on the completed state space.
-/
namespace Theory.MaxwellReadings
noncomputable section
open Matrix SpinPoincare PhotonField FieldPolynomials

theorem commute_of_maps {D : Detector} (e : D.emit = launch) (a : D.absorb = receive)
    {f k : Test} (sep : separated f k) :
    Commute (strengthField D f) (strengthField D k) := by
  apply commute_iff.mpr
  rw [e,a]
  exact LightKernel.exchange sep

theorem spacelike_commutation {f k : Test} (sep : separated f k) :
    Commute (strengthField photon f) (strengthField photon k) :=
  commute_of_maps rfl rfl sep

theorem spacelike_exchange {f k : Test} (sep : separated f k) (p l : List Test) :
    correlation photon (p ++ f :: k :: l) = correlation photon (p ++ k :: f :: l) :=
  swap_iff.mpr (spacelike_commutation sep) p l

theorem free_maxwell :
    (∀ g f b x, (spin g b)ᵀ * matrixAt (photon.change g f) b (event g x) * spin g b =
      matrixAt f b x) ∧
    (∀ f, divergence f → strengthField photon f = 0) ∧
    (∀ g f p, transform photon g (strengthField photon f p) =
      strengthField photon (photon.change g f) (transform photon g p)) ∧
    (∀ f g, separated f g → Commute (strengthField photon f) (strengthField photon g)) ∧
    (∀ b : Bool, ∃ f g, photon.emit f (!b) = 0 ∧
      vacuum (strengthField photon g (strengthField photon f 1)) ≠ 0) :=
  ⟨covariant,photon_equations,frame_covariance,fun _ _ => spacelike_commutation,both_helicities⟩

theorem free_vacuum :
    (∀ l, (photonState photon).W l = correlation photon (l.map Subtype.val)) ∧
      (∃ u : realTests, 0 < ((photonState photon).W [u,u]).re) ∧
      ∃ U : Ordinary →* ((model photon).F ≃ₗᵢ[ℂ] (model photon).F),
        (∀ u, U u (WightmanDomain.Ω (model photon)).val = (WightmanDomain.Ω (model photon)).val) ∧
        ∀ (g : Lifted) (l : List realTests),
          U (projection g) ((model photon).j (WightmanDomain.ket l)) =
            (model photon).j (WightmanDomain.ket (l.map (frameTest covariant g))) :=
  ⟨(setup_vacuum carry).1,(setup_vacuum carry).2,vacuum_unitary rfl rfl rfl⟩

end
end Theory.MaxwellReadings
