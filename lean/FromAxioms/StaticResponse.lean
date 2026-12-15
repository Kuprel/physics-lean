import FromAxioms.TreeResponse

/-!
# Static exchange from the Maxwell equation and the Dirac rest current

Every potential solving the ungauged equation at nonzero spatial
momentum gives the same field strength. Its Maxwell energy is exactly
the minimum under Gauss's constraint. Subtracting the individual self
energies gives the one-photon predicate for any such choice of potentials.
-/

namespace FromAxioms.StaticResponse
noncomputable section
open Forces QEDScattering TreeResponse

theorem field_equation (k A J : Four) (h : candidate1 1 (-1) k A = J) (i j : Fin 4) :
    ksq k * waveField k A i j = waveField k J i j := by
  rw [← h]
  unfold waveField candidate1
  ring

theorem unique_field (k A B J : Four) (hk : ksq k ≠ 0)
    (ha : candidate1 1 (-1) k A = J) (hb : candidate1 1 (-1) k B = J) :
    waveField k A = waveField k B := by
  funext i j
  apply mul_left_cancel₀ hk
  rw [field_equation k A J ha, field_equation k B J hb]

def Solves (A : ℝ → Four → Four) : Prop :=
  ∀ q k, k 0 = 0 → ksq k ≠ 0 → candidate1 1 (-1) k (A q k) = restCurrent q

theorem existence (ξ : ℝ) : Solves (fun q k => photon ξ k (restCurrent q)) := by
  intro q k h₀ hk
  apply (photon_maxwell ξ k (restCurrent q) hk ?_).1
  simp [rest_current, kdot, Fin.sum_univ_four, h₀]

def energy (A : ℝ → Four → Four) (q : ℝ) (k : Four) :=
  maxwellStress (waveField k (A q k)) 0 0

theorem energy_eq {A : ℝ → Four → Four} (h : Solves A) (q : ℝ) (k : Four)
    (h₀ : k 0 = 0) (hk : ksq k ≠ 0) : energy A q k = ground k q := by
  have hc : kdot k (restCurrent q) = 0 := by simp [rest_current, kdot, Fin.sum_univ_four, h₀]
  have he : k ⬝ᵥ k = ksq k := by simp [dotProduct, ksq_eq, Fin.sum_univ_four, h₀]
  have hn : k ⬝ᵥ k ≠ 0 := by rwa [he]
  rw [energy, unique_field k _ (QEDScattering.photon 1 k (restCurrent q)) _ hk
    (h q k h₀ hk) (existence 1 q k h₀ hk),
    photon_conserved 1 k _ hc, wave_energy, ground_energy _ _ hn, he]
  simp [waveField, rest_current, h₀]
  field_simp
  rw [ksq_eq, h₀]
  ring

def between (A : ℝ → Four → Four) (q₁ q₂ : ℝ) (k : Four) :=
  energy A (q₁ + q₂) k - energy A q₁ k - energy A q₂ k

theorem one_photon_of_maxwell {A : ℝ → Four → Four} (h : Solves A) (ξ q₁ q₂ : ℝ) :
    PhysicalInputs.OnePhoton (between A q₁ q₂) ξ q₁ q₂ := by
  intro k h₀ hk
  rw [between, energy_eq h _ _ h₀ hk, energy_eq h _ _ h₀ hk, energy_eq h _ _ h₀ hk]
  exact one_photon ξ q₁ q₂ k h₀ hk

theorem sign {A : ℝ → Four → Four} (h : Solves A) (q₁ q₂ : ℝ) (k : Four)
    (h₀ : k 0 = 0) (hk : ksq k ≠ 0) :
    (0 < between A q₁ q₂ k ↔ 0 < q₁ * q₂) ∧
    (between A q₁ q₂ k < 0 ↔ q₁ * q₂ < 0) := by
  rw [one_photon_of_maxwell h 1 q₁ q₂ k h₀ hk]
  apply static_exchange_sign _ _ _ _ h₀
  rw [ksq_eq, h₀] at hk
  simpa [sq] using hk

end
end FromAxioms.StaticResponse
