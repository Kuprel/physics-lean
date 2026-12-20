import math.TraceSpectrum

/-!
# A free tower with specified integer energies

Use the full square-summable space on occupation numbers. In
particular, no matrix trace relation or definition by transport is
used in specifying its inner product or Hamiltonian.
-/
namespace Theory.BosonLevels
noncomputable section
set_option autoImplicit false
open DiagonalEnergy EnergyMultiplicities QuantumField Module
open scoped InnerProductSpace
variable {ι : Type*}

def flow (q : ι → ℕ) : Stone.Flow (Space ι) where
  U := FockMotion.flow (fun i => q i)
  zero := FockMotion.zero_time _
  add := FockMotion.add_time _
  strong := FockMotion.strong_continuity _

variable [DecidableEq ι]

def basis (i : ι) : Space ι := ket i 1

theorem on_basis (q : ι → ℕ) (i : ι) : basis i ∈ level (flow q) (q i) := by
  intro t
  rw [basis,flow]
  exact (FockMotion.on_ket (fun j => q j) t i 1).trans (by rw [mul_neg,neg_mul])

theorem read_basis (x : Space ι) (i : ι) : ⟪basis i,x⟫_ℂ = x i := by
  simp [basis,ket,lp.inner_single_left,RCLike.inner_apply]

theorem total : CyclicIsometry.Total (basis (ι := ι)) := by
  intro x hx
  apply lp.ext
  funext i
  exact (read_basis x i).symm.trans (hx i)

theorem orthonormal : Orthonormal ℂ (basis (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [read_basis,basis,ket,lp.single_apply,Pi.single_apply]

omit [DecidableEq ι] in
theorem dimension (q : ι → ℕ) (p : ℕ) [Finite {i // q i = p}] :
    finrank ℂ (level (flow q) p) = Nat.card {i // q i = p} := by
  classical
  exact EnergyMultiplicities.multiplicity total (on_basis q) orthonormal.linearIndependent p

end
end Theory.BosonLevels
