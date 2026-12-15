import FromAxioms.QuantumField

/-!
# Restricting the free Hamiltonians to one particle

Apply a creation operator just once to the vacuum, then take the linear
span. Both statistics give the same diagonal restriction, after removing
the vacuum energy. A single annihilation recovers each amplitude.
-/

namespace FromAxioms.OneParticle

open QuantumField Complex
noncomputable section

variable {M V : Type*} [AddCommGroup V] [Module ℂ V]

structure Modes (M V : Type*) [DecidableEq M] [AddCommGroup V] [Module ℂ V] where
  vacuum : V
  nonzero : vacuum ≠ 0
  create : M → Module.End ℂ V
  remove : M → Module.End ℂ V
  pair : ∀ i j, remove i (create j vacuum) = if i = j then vacuum else 0

variable [DecidableEq M]

def boson (M : Type*) [DecidableEq M] : Modes M (Fock M) where
  vacuum := 1
  nonzero := one_ne_zero
  create := fockRaise
  remove := fockLower
  pair i j := by
    have h := congrArg (fun A : Module.End ℂ (Fock M) => A 1) (fock_commutator i j)
    split_ifs at h ⊢ <;> simpa [Module.End.mul_apply, fockLower_one] using h

def fermion (M : Type*) [DecidableEq M] : Modes M (FermiSpace M) where
  vacuum := 1
  nonzero := one_ne_zero
  create := fermiRaise
  remove := fermiLower
  pair i j := by
    have h := congrArg (fun A : Module.End ℂ (FermiSpace M) => A 1) (fermi_mixed i j)
    split_ifs at h ⊢ <;> simpa [Module.End.mul_apply, fermiLower_one] using h

namespace Modes

variable (D : Modes M V)

def sector : Submodule ℂ V := Submodule.span ℂ (Set.range fun i => D.create i D.vacuum)

variable [Fintype M]

def one : (M → ℂ) →ₗ[ℂ] V where
  toFun c := ∑ i, c i • D.create i D.vacuum
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [Finset.smul_sum, smul_smul]

theorem lower (i : M) (c : M → ℂ) : D.remove i (D.one c) = c i • D.vacuum := by
  change D.remove i (∑ j, c j • D.create j D.vacuum) = _
  rw [map_sum, Finset.sum_eq_single i]
  · simp [D.pair]
  · intro j _ hj
    simp [D.pair, Ne.symm hj]
  · simp

theorem faithful : Function.Injective D.one := by
  intro a b h
  funext i
  apply smul_left_injective ℂ D.nonzero
  exact (D.lower i a).symm.trans ((congrArg (D.remove i) h).trans (D.lower i b))

theorem sector_eq : D.sector = LinearMap.range D.one := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [one, Pi.single_apply]
  · rintro _ ⟨c, rfl⟩
    exact D.sector.sum_mem fun i _ => D.sector.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The normal ordered operator Σ ωᵢ aᵢ† aᵢ. -/
def hamiltonian (ω : M → ℝ) : Module.End ℂ V := fermiEnergy ω D.remove D.create

theorem restrict_energy (ω : M → ℝ) (c : M → ℂ) :
    D.hamiltonian ω (D.one c) = D.one (fun i => (ω i : ℂ) * c i) := by
  unfold hamiltonian fermiEnergy
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, lower,
    map_smul, smul_smul]
  rfl

/-- The initial coefficients evolved by the energy of one excitation. -/
def state (ω : M → ℝ) (c : M → ℂ) (t : ℝ) : V :=
  D.one fun i => phase (t * (-ω i)) * c i

theorem start (ω : M → ℝ) (c : M → ℂ) : D.state ω c 0 = D.one c := by
  simp [state, phase]

theorem invariant (ω : M → ℝ) (c : M → ℂ) (t : ℝ) : D.state ω c t ∈ D.sector :=
  D.sector_eq.symm ▸ LinearMap.mem_range_self _ _

theorem generator (ω : M → ℝ) (c : M → ℂ) (t : ℝ) :
    D.one (fun i => deriv (fun u => phase (u * (-ω i)) * c i) t) =
      -I • D.hamiltonian ω (D.state ω c t) := by
  unfold state
  rw [restrict_energy, ← map_smul]
  congr 1
  funext i
  rw [((phase_derivative ((hasDerivAt_id' t).mul_const (-ω i))).mul_const (c i)).deriv]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, ofReal_neg]
  ring

end Modes

theorem boson_energy [Fintype M] (ω : M → ℝ) :
    (boson M).hamiltonian ω = modeEnergy ω fockLower fockRaise -
      (∑ i, (ω i : ℂ) / 2) • (1 : Module.End ℂ (Fock M)) := by
  rw [modeEnergy_eq, add_sub_cancel_right]
  rfl

theorem fermion_energy [Fintype M] (ω : M → ℝ) :
    (fermion M).hamiltonian ω = fermiEnergy ω fermiLower fermiRaise := rfl

end
end FromAxioms.OneParticle
