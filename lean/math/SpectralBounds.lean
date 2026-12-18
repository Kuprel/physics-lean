import math.PremiseLinks

namespace Theory.PremiseLinks

open Matrix Filter Topology

noncomputable section

section SpinStatistics

open SpinStatistics
open scoped ComplexOrder

/-- No energy in the set lies below the selected lower bound.
The bound need not belong to the spectrum. -/
def EnergyFloor (energies : Set ℝ) (e₀ : ℝ) : Prop :=
  ∀ e ∈ energies, e₀ ≤ e

/-- **The boson rule for spin 1/2 breaks the energy bound.** Let the antiparticle operators obey the rule of
bosons, `b b† - b† b = 1`, and let some state be empty of antiparticles. In a state with no
particles the energy, in units of `ω` and up to a constant, is `-b b†`. Its values then have
no floor at all. -/
theorem boson_rule_has_no_floor {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b bd : V →ₗ[ℂ] V) (hcomm : ∀ v, b (bd v) - bd (b v) = v)
    (vac : V) (hvac : b vac = 0) (hne : vac ≠ 0) :
    ¬ ∃ e₀, EnergyFloor {μ : ℝ | ∃ w : V, w ≠ 0 ∧ -(b (bd w)) = (μ : ℂ) • w} e₀ := by
  rintro ⟨e₀, hfloor⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-e₀)
  obtain ⟨w, hw, hval⟩ := commutator_energy_has_no_floor b bd hcomm vac hvac hne n
  have hmem : (-((n : ℝ) + 1)) ∈ {μ : ℝ | ∃ w : V, w ≠ 0 ∧ -(b (bd w)) = (μ : ℂ) • w} :=
    ⟨w, hw, by rw [hval]; push_cast; rfl⟩
  have := hfloor _ hmem
  linarith

/-- **The fermion rule meets the energy bound.** With `b b† + b† b = 1` every value of the energy
`a† a - b b† + 1` is at least `0`, so its values have the floor that the energy bound asks for. -/
theorem fermion_rule_meets_floor {n : Type*} [Fintype n] [DecidableEq n]
    (a b : Matrix n n ℂ) (hb : b * bᴴ + bᴴ * b = 1) :
    EnergyFloor {μ : ℝ | ∃ w : n → ℂ, w ≠ 0 ∧ (aᴴ * a - b * bᴴ + 1) *ᵥ w = (μ : ℂ) • w} 0 := by
  rintro μ ⟨w, hw, hμ⟩
  have h0 := (fermion_energy_has_a_floor a b hb).dotProduct_mulVec_nonneg w
  rw [hμ, dotProduct_smul, smul_eq_mul] at h0
  have hs : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr hw
  rw [Complex.le_def] at h0
  rw [Complex.lt_def] at hs
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h0 hs
  nlinarith [h0.1, hs.1]
end SpinStatistics

section PushPull

/-- **Masses attract, from the energy bound.** Measure the energy of each body at rest from the floor `e₀`,
so its mass is `e - e₀`. If the energy bound puts no energy below `e₀` and each body has energy other than
`e₀`, both masses are positive, and the exchange of a spin-2 carrier gives a negative
potential energy: the bodies pull together. The carrier is the copy of the two-site lattice
field of `Links.like_charges_repel_and_masses_attract`, with mass parameter `mass`. -/
theorem masses_attract_of_floor (mass : ℝ) (hmass : mass ≠ 0) (energies : Set ℝ) (e₀ : ℝ)
    (hFloor : EnergyFloor energies e₀) (e₁ e₂ : ℝ) (h₁ : e₁ ∈ energies) (h₂ : e₂ ∈ energies)
    (hne₁ : e₁ ≠ e₀) (hne₂ : e₂ ≠ e₀) :
    Links.pairPotential (QuantumField.twoSiteG mass) Links.spinTwoCopyWeight 0 1
        (Links.spinTwoCopySource (Forces.staticStress (e₁ - e₀)))
        (Links.spinTwoCopySource (Forces.staticStress (e₂ - e₀))) < 0 := by
  have p₁ : 0 < e₁ - e₀ := sub_pos.mpr (lt_of_le_of_ne (hFloor e₁ h₁) (Ne.symm hne₁))
  have p₂ : 0 < e₂ - e₀ := sub_pos.mpr (lt_of_le_of_ne (hFloor e₂ h₂) (Ne.symm hne₂))
  exact (Links.like_charges_repel_and_masses_attract mass hmass (e₁ := 1) (e₂ := 1)
    (by norm_num) (mul_pos p₁ p₂)).2

/-- The hypotheses can hold: the energies `0` and `1`, with the floor at `0`, and two bodies
of energy `1`. -/
theorem floor_can_hold :
    EnergyFloor {0, 1} 0 ∧ (1 : ℝ) ∈ ({0, 1} : Set ℝ) ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨fun e he => ?_, by simp, one_ne_zero⟩
  rcases he with rfl | rfl <;> norm_num
end PushPull
end
end Theory.PremiseLinks
