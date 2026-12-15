import FromAxioms.PalatiniVariation
import FromAxioms.Maxwell

/-!
# Force on matter from local stationarity

Combine the metric variation with the divergence theorem for Maxwell stress.
The metric field equation and the force on the material source are outputs.
-/
namespace FromAxioms.EinsteinForce
open Matrix Curvature FirstOrderAction PalatiniVariation Maxwell
noncomputable section
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

theorem from_action (δ : Fin n → Derivation ℝ A A) (g gi : Mat n A)
    (hδ : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (s : A) (hs : IsUnit s) (hv : Volume δ (leviCivita δ g gi) s)
    (P : Fin n → A) (Λ : A) (hΛ : ∀ i, δ i Λ = 0)
    (κ : ℝ) (hκ : κ ≠ 0) (M : Mat n A) (hM : Mᵀ = M)
    (h : Stationary δ (leviCivita δ g gi) g gi s Λ κ
      (stress g gi (fieldStrength δ P) + M)) (b : Fin n) :
    divergence δ (leviCivita δ g gi) gi M b =
      -∑ c, ∑ d, Maxwell.current δ (leviCivita δ g gi) gi (fieldStrength δ P) c *
        gi c d * fieldStrength δ P b d := by
  have ht := leviCivita_torsion_free δ g gi hg
  have hc := leviCivita_compatible δ g gi hg hi
  have hE := (equation δ _ g gi s hδ hg hi ht hc hs hv Λ κ (stress g gi (fieldStrength δ P) + M)
    (by rw [transpose_add,stress_symm g gi hg hi,hM])).mp h
  exact lorentz_force_of_metric δ g gi hδ hg hi P Λ hΛ κ hκ M hE b

end
end FromAxioms.EinsteinForce

