import FromAxioms.OneParticle

/-!
# Wavefunctions recovered by annihilating one particle

The spacetime coordinates are time and three Cartesian positions, in
that order. The raised time derivative is minus the time derivative
in signature (−,+,+,+). The derivatives below are ordinary derivatives
along straight coordinate lines, evaluated at the event in question.
-/

namespace FromAxioms.ParticleWaves

open OneParticle QuantumField Complex
noncomputable section

abbrev Event := Fin 4 → ℝ

variable {m : ℝ} {M : Type*} [Fintype M] (p : M → Wigner.Shell m)

def plane (q : Wigner.Shell m) (x : Event) :=
  shellWave q.momentum (x 0) (x 1) (x 2) (x 3)

def frequency (j : M) := (p j).momentum 0

def space (x : Event) : Event := ![0, x 1, x 2, x 3]

omit [Fintype M] in
theorem separate (j : M) (x : Event) :
    plane (p j) x = plane (p j) (space x) * phase (x 0 * (-frequency p j)) := by
  unfold plane shellWave frequency
  rw [← phase_add]
  simp [space]
  congr 1
  ring

def line (x : Event) (μ : Fin 4) (r : ℝ) : Event :=
  x + Pi.single μ (if μ = 0 then -r else r)

theorem along (q : Wigner.Shell m) (x : Event) (μ : Fin 4) (r : ℝ) :
    plane q (line x μ r) = phase (r * q.momentum μ) * plane q x := by
  unfold plane shellWave
  rw [← phase_add]
  congr 1
  fin_cases μ <;> simp [line] <;> ring

section Packet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def packet (c : M → V) (x : Event) : V := ∑ j, plane (p j) x • c j

def grad (μ : Fin 4) (ψ : Event → V) (x : Event) : V :=
  deriv (fun r => ψ (line x μ r)) 0

theorem derivative (c : M → V) (μ : Fin 4) (x : Event) :
    HasDerivAt (fun r => packet p c (line x μ r))
      (packet p (fun j => ((p j).momentum μ * I : ℂ) • c j) x) 0 := by
  unfold packet
  simp_rw [along]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  apply (((phase_derivative ((hasDerivAt_id' (0 : ℝ)).mul_const ((p i).momentum μ))).mul_const
    (plane (p i) x)).smul_const (c i)).congr_deriv
  simp [phase, smul_smul, mul_comm]

theorem gradient (c : M → V) (μ : Fin 4) :
    grad μ (packet p c) = packet p (fun j => ((p j).momentum μ * I : ℂ) • c j) :=
  funext fun x => (derivative p c μ x).deriv

theorem twice (c : M → V) (μ : Fin 4) (x : Event) :
    grad μ (grad μ (packet p c)) x =
      ∑ i, (-((p i).momentum μ : ℂ) ^ 2) • (plane (p i) x • c i) := by
  rw [gradient, gradient, packet]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul _ _ (c i), ← sq, mul_pow, I_sq, mul_neg_one, smul_comm]

theorem dispersion (q : Wigner.Shell m) :
    q.momentum 0 ^ 2 = q.momentum 1 ^ 2 + q.momentum 2 ^ 2 + q.momentum 3 ^ 2 + m ^ 2 := by
  have h := q.on_shell
  unfold Wigner.interval at h
  linarith

def KG (mass : ℝ) (ψ : Event → V) : Prop :=
  ∀ x, grad 0 (grad 0 ψ) x = grad 1 (grad 1 ψ) x + grad 2 (grad 2 ψ) x +
    grad 3 (grad 3 ψ) x - (mass : ℂ) ^ 2 • ψ x

theorem klein_gordon (c : M → V) : KG m (packet p c) := by
  intro x
  simp only [twice, packet, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun r : ℝ => (r : ℂ)) (dispersion (p i))
  push_cast at h
  rw [h]
  module

end Packet

/-- The spatial Fourier sum of annihilations on the evolved state lands
in the vacuum line. Its coefficient is the spacetime wavefunction. -/
theorem readout [DecidableEq M] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Modes M V) (c a : M → ℂ) (x : Event) :
    ∑ j, (a j * plane (p j) (space x)) •
      D.remove j (D.state (frequency p) c (x 0)) =
      packet p (fun j => c j * a j) x • D.vacuum := by
  rw [packet, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Modes.state, Modes.lower, smul_smul, separate p j x, smul_eq_mul]
  congr 1
  ring

theorem boson_klein_gordon [DecidableEq M] (f : Fock M) (hf : f ∈ (boson M).sector) :
    ∃ c : M → ℂ, f = (boson M).one c ∧ KG m (packet p c) ∧
      ∀ x, (∑ j, plane (p j) (space x) •
        fockLower j ((boson M).state (frequency p) c (x 0))) = packet p c x • (1 : Fock M) := by
  rw [Modes.sector_eq] at hf
  obtain ⟨c, rfl⟩ := hf
  refine ⟨c, rfl, klein_gordon p c, fun x => ?_⟩
  simpa [boson] using readout p (boson M) c (fun _ => 1) x

end
end FromAxioms.ParticleWaves
