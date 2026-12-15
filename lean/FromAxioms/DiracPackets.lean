import FromAxioms.ParticleWaves
import FromAxioms.QED

/-!
# The Dirac equation on the fermionic one-particle sector

Apply the Clifford factor to arbitrary spinor data. It produces exactly
the positive-branch polarizations on the mass shell, including at zero
mass. The spacetime field is obtained componentwise by annihilation.
-/

namespace FromAxioms.DiracPackets

open Matrix Complex ParticleWaves OneParticle QuantumField
open Soft (gam slash)
noncomputable section

abbrev Spinor := Fin 4 → ℂ

variable {m : ℝ}

def polarize (q : Wigner.Shell m) (b : Spinor) : Spinor :=
  slash gam q.momentum *ᵥ b + (I * m) • b

theorem on_shell (q : Wigner.Shell m) (b : Spinor) :
    slash gam q.momentum *ᵥ polarize q b = (I * m) • polarize q b := by
  rw [polarize, mulVec_add, mulVec_mulVec, QED.massive_square _ m (dispersion q),
    smul_mulVec, one_mulVec, mulVec_smul, smul_add, smul_smul, add_comm]

/-- Projection onto the allowed spinors. Only the energy is inverted,
so the same formula works on the light cone. -/
def project (q : Wigner.Shell m) (u : Spinor) : Spinor :=
  polarize q (((2 * -q.momentum 0 : ℝ) : ℂ)⁻¹ • (gam 0 *ᵥ u))

theorem project_fix (q : Wigner.Shell m) (u : Spinor)
    (hu : slash gam q.momentum *ᵥ u = (I * m) • u) : project q u = u := by
  have h := Soft.slash_anticomm gam Soft.gam_clifford q.momentum (Pi.single 0 1)
  rw [QED.slash_single, QED.dot_expand, QED.real_smul_matrix] at h
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), mul_one, mul_zero, add_zero] at h
  have v := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A *ᵥ u) h
  simp only [add_mulVec, ← mulVec_mulVec, hu, mulVec_smul, smul_mulVec, one_mulVec] at v
  let z : ℂ := ((2 * -q.momentum 0 : ℝ) : ℂ)
  have hz : z ≠ 0 := ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (neg_ne_zero.mpr q.energy_pos.ne'))
  rw [project, polarize, mulVec_smul, smul_comm (I * m : ℂ), ← smul_add, v]
  exact inv_smul_smul₀ hz u

theorem all_polarizations (q : Wigner.Shell m) (u : Spinor) :
    (∃ b, polarize q b = u) ↔ slash gam q.momentum *ᵥ u = (I * m) • u := by
  constructor
  · rintro ⟨b, rfl⟩
    exact on_shell q b
  · intro hu
    exact ⟨_, project_fix q u hu⟩

theorem nontrivial (q : Wigner.Shell m) : ∃ b, polarize q b ≠ 0 := by
  obtain ⟨u, hu, he⟩ := (QED.dirac_solution_iff q.momentum m).2 (dispersion q)
  obtain ⟨b, rfl⟩ := (all_polarizations q u).2 he
  exact ⟨b, hu⟩

def Dirac (mass : ℝ) (ψ : Event → Spinor) : Prop :=
  ∀ x, ∑ μ, gam μ *ᵥ grad μ ψ x = -(mass : ℂ) • ψ x

variable {M : Type*} [Fintype M] (p : M → Wigner.Shell m) (b : M → Spinor)

def wave (c : M → ℂ) : Event → Spinor :=
  packet p fun i => c i • polarize (p i) (b i)

theorem dirac (c : M → ℂ) : Dirac m (wave p b c) := by
  intro x
  unfold wave
  simp_rw [ParticleWaves.gradient, packet, mulVec_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := polarize (p i) (b i)
  calc
    _ = (plane (p i) x * c i * I) • (slash gam (p i).momentum *ᵥ u) := by
      rw [slash, sum_mulVec, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      rw [QED.real_smul_matrix, smul_mulVec, mulVec_smul, mulVec_smul, mulVec_smul]
      dsimp [u]
      module
    _ = _ := by
      unfold u
      rw [on_shell]
      simp only [smul_smul]
      congr 1
      linear_combination (plane (p i) x * c i * m) * I_mul_I

theorem fermion_dirac [DecidableEq M] (f : FermiSpace M) (hf : f ∈ (fermion M).sector) :
    ∃ c : M → ℂ, f = (fermion M).one c ∧ Dirac m (wave p b c) ∧
      ∀ (x : Event) (k : Fin 4),
        ∑ j, (polarize (p j) (b j) k * plane (p j) (space x)) •
          fermiLower j ((fermion M).state (frequency p) c (x 0)) =
          wave p b c x k • (1 : FermiSpace M) := by
  rw [Modes.sector_eq] at hf
  obtain ⟨c, rfl⟩ := hf
  refine ⟨c, rfl, dirac p b c, fun x k => ?_⟩
  simpa only [wave, packet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fermion] using
    readout p (fermion M) c (fun j => polarize (p j) (b j) k) x

end
end FromAxioms.DiracPackets
