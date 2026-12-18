import math.NetworkModes

/-!
# Exact excitation gap on any finite graph

All fields here act on the polynomial Fock domain. The lowest excitation
is a single quantum in a constant mode. Its energy above the vacuum is
the absolute value of the mass parameter, regardless of the edges.
This concerns a free scalar Hamiltonian.
-/

namespace Theory.FluxGraph.Modes
open Matrix QuantumField
noncomputable section

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {G : FluxGraph V E} {m : ℝ} (M : G.Modes m)

def field : Module.End ℂ (Fock V) :=
  hamiltonian (G.stiffness m) (siteQ M.O M.ω) (siteP M.O M.ω)

theorem diagonal_field : M.field = modeEnergy M.ω fockLower fockRaise :=
  site_hamiltonian _ _ M.left M.right _ M.positive M.spectral

theorem klein_gordon (x : V) :
    rate M.field (rate M.field (siteQ M.O M.ω x)) =
      -∑ y, ((G.stiffness m x y : ℝ) : ℂ) • siteQ M.O M.ω y := by
  have symm : (G.stiffness m)ᵀ = G.stiffness m := by simp [stiffness]
  exact lattice_klein_gordon _ (fun i j => congrArg (fun A => A j i) symm) _ _
    (siteQ_comm M.O M.ω) (siteP_comm M.O M.ω) (site_canonical M.O M.right M.ω M.positive) x

def energies : Set ℝ := {r | ∃ f : Fock V, f ≠ 0 ∧ M.field f = (r : ℂ) • f}

theorem energy_iff (r : ℝ) : r ∈ M.energies ↔ ∃ s, r = level M.ω s := by
  change (∃ f : Fock V, f ≠ 0 ∧ M.field f = (r : ℂ) • f) ↔ _
  rw [M.diagonal_field, fock_levels]
  simp

theorem vacuum : IsLeast M.energies (level M.ω 0) := by
  refine ⟨(M.energy_iff _).mpr ⟨0,rfl⟩,fun r hr => ?_⟩
  obtain ⟨s,rfl⟩ := (M.energy_iff _).mp hr
  exact (fock_energy_floor M.ω M.positive s).1

theorem vacuum_unique (f : Fock V) (h : M.field f = ((level M.ω 0 : ℝ) : ℂ) • f) :
    f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
  rw [M.diagonal_field] at h
  exact fock_vacuum_unique M.ω M.positive f h

theorem cost (s : V →₀ ℕ) (hs : s ≠ 0) : level M.ω 0 + |m| ≤ level M.ω s := by
  have ex : ∃ k, s k ≠ 0 := by
    by_contra! h
    exact hs (by ext k; simp [h])
  obtain ⟨k,hk⟩ := ex
  rw [level_eq M.ω s]
  refine add_le_add_right ((M.lower k).trans ?_) _
  have hk' : 1 ≤ (s k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  exact (le_mul_of_one_le_right (M.positive k).le hk').trans
    (Finset.single_le_sum (f := fun i => M.ω i * (s i : ℝ))
      (fun i _ => mul_nonneg (M.positive i).le (Nat.cast_nonneg _)) (Finset.mem_univ k))

/-- A lowest excited eigenvalue, with no limiting argument. -/
theorem gap [Nonempty V] :
    IsLeast {r ∈ M.energies | level M.ω 0 < r} (level M.ω 0 + |m|) := by
  obtain ⟨k,hk⟩ := M.zero_mode
  have pos := M.positive k
  rw [hk] at pos
  refine ⟨⟨(M.energy_iff _).mpr ⟨Finsupp.single k 1,?_⟩,lt_add_of_pos_right _ pos⟩,?_⟩
  · rw [level_eq M.ω (Finsupp.single k 1)]
    simp [Finsupp.single_apply,hk]
  · rintro r ⟨hr,gt⟩
    obtain ⟨s,rfl⟩ := (M.energy_iff _).mp hr
    exact M.cost s (fun h => gt.ne (congrArg (level M.ω) h.symm))

theorem momentum_sq (k : V) : (√(M.decay k))^2 = M.decay k :=
  Real.sq_sqrt (by rw [M.dirichlet]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Match the dispersion relation of one mode to a continuum plane wave.
This is a frequency comparison, without identifying the underlying spaces. -/
theorem wave_match (k : V) (t x : ℝ) :
    second (fun s => wave (√(M.decay k)) (M.ω k) s x) t =
      second (wave (√(M.decay k)) (M.ω k) t) x -
        (m : ℂ)^2 * wave (√(M.decay k)) (M.ω k) t x := by
  rw [klein_gordon_plane_wave, M.momentum_sq, decay]
  ring

theorem slow_match (hm : 0 < m) (k : V) (t x : ℝ) :
    ‖schrodingerResidual m
      (fun s y => phase (m*s) * wave (√(M.decay k)) (M.ω k) s y) t x‖ ≤
        (M.decay k)^2 / (8*m^3) := by
  have h := slow_quantum_obeys_schrodinger m (√(M.decay k)) t x hm
  rw [show 4 = (2:ℕ)*2 by decide, pow_mul, M.momentum_sq,
    show m^2 + M.decay k = (M.ω k)^2 by unfold decay; ring,
    Real.sqrt_sq (M.positive k).le] at h
  exact h

end
end Theory.FluxGraph.Modes
