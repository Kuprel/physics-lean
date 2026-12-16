import FromAxioms.VectorReadings
import FromAxioms.MixedEmission
import FromAxioms.PhysicalEmission
import FromAxioms.RadiativeModes
import FromAxioms.SoftResponse
import FromAxioms.StaticResponse

/-!
# Using the measured vector response

These consequences take the experimental response on the incoming
wave. Particle data, hard scattering, the static current and the
existence of a free light mode retain their original scopes.
-/
namespace FromAxioms.VectorApplications
noncomputable section
open VectorReadings SourceNode Forces QEDScattering Matrix Filter Topology
variable {J : Probe}

theorem polarization (h : A19.flux J) (q a : Four) (hq : q ≠ 0)
    (hw : response J q a = 0) (hn : ¬ ∃ t : ℝ, a = t • q) :
    PremiseLinks.MasslessTransverse minkowski q a := by
  rw [maxwell h] at hw
  exact RadiativeModes.photon q a hq hw hn

theorem mixed (h : A19.flux J) {ι : Type*} [Fintype ι] (d : SoftShell.Mixed.Channel ι)
    (B : SoftShell.Hard d.u) (a : Four) (hq : d.q ≠ 0)
    (hw : response J d.q a = 0) (hn : ¬ ∃ t : ℝ, a = t • d.q) :
    ∃ w : PremiseLinks.MasslessTransverse minkowski d.q a, d.Forced B w.1 0 (Emission.vec a) := by
  rw [maxwell h] at hw
  exact d.photon B a hq hw hn

theorem scalar (h : A19.flux J) {D : ScalarExchange.Model} (hard : PhysicalEmission.Hard D)
    {a : Four} (hw : response J D.q a = 0) (hn : ¬ ∃ c : ℝ, a = c • D.q) :
    PremiseLinks.MasslessTransverse minkowski D.q a ∧
      PhysicalEmission.Forced D (PhysicalEmission.electric a)
        (PhysicalEmission.coefficient D fun p => minkowski p a) := by
  rw [maxwell h] at hw
  exact PhysicalEmission.vector hard hw hn

open DiracResponse ComptonResponse SoftResponse

theorem spinor (h : A19.flux J) {m : ℝ} {p q a : Four} {u : Spinor}
    (hu : dirac m p *ᵥ u = 0) (hp : Soft.dot p p = -m^2)
    (hw : response J q a = 0) (ha : ¬ ∃ s : ℝ, a = s • q)
    (hn : Soft.dot p q ≠ 0) (e : ℝ) :
    let residue := deriv (TreeResponse.coupled minkowski e m p (p+q) a) 0 *
      (minkowski (p+q) (p+q) + m^2)⁻¹
    (∃ Ψ, Family m e p q a u Ψ) ∧
      ∀ Ψ, Family m e p q a u Ψ →
        Tendsto (fun t : ℝ => t • velocity (Ψ t) (p + t • q)) (𝓝[≠] 0) (𝓝 (residue • u)) := by
  rw [maxwell h] at hw
  exact same_factor hu hp hw ha hn e

theorem exchange (h : A19.flux J) (ξ q₁ q₂ : ℝ) :
    ∃ A : ℝ → Four → Four,
      (∀ q k, k 0 = 0 → ksq k ≠ 0 → response J k (A q k) = QEDScattering.restCurrent q) ∧
      PhysicalInputs.OnePhoton (StaticResponse.between A q₁ q₂) ξ q₁ q₂ := by
  rw [maxwell h]
  exact ⟨_,StaticResponse.existence ξ,
    StaticResponse.one_photon_of_maxwell (StaticResponse.existence ξ) ξ q₁ q₂⟩

open PhotonEnergy PhotonFromStability
theorem flat {G : Type*} {s : G → Set ℝ} {gen : G} {vac M g b d u v : ℝ}
    (h : A19.flux J) (floor : A22 s) (trials : A22.vectorTrials s gen vac M g b d u v)
    (mode : lightMode M g b d u v) :
    PhysicalInputs.VectorEquation (response J) 1 (-1) 0 ∧
      b = -1 ∧ d = -g ∧ v = 0 ∧ u = 0 ∧ g^2 ≤ 1 := by
  obtain ⟨form,_,_,hb,hd,hv,_,hg,w⟩ := two_derivative_electromagnetism h floor trials
  exact ⟨form,hb,hd,hv,w.mp mode,hg⟩

open LocalInertial CoordinateChange Curvature
theorem curved (h : A19.flux J) {R : Type*} [CommRing R] [Algebra ℝ R]
    (δ : Fin 4 → Derivation ℝ R R) (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R)
    (Γ : Fin 4 → Mat 4 R) (E : Mat 4 ℝ) (F : Mat 4 R)
    (hx : Coordinates δ x) {G q : Mat 4 R} (hi : G*q = 1)
    (hc : Compatible δ Γ G) (he : Eᵀ * p.mapMatrix G * E = Curvature.flat)
    (hf : Fᵀ = -F) (j : Fin 4 → R) :
    localValue δ p x Γ E F G (law J) = read p E j ↔ p ∘ Maxwell.current δ Γ q F = p ∘ j :=
  extension δ p x Γ E F hx hi hc he hf _ (calibrated h δ p x hx) j

end
end FromAxioms.VectorApplications
