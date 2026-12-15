import FromAxioms.CompletedFock
import FromAxioms.FockMotion

/-!
# Real-time lattice dynamics

Restrict the Hilbert-space motion to the dense polynomial domain.
Differentiate a conjugated observable there by expanding only the
input vector. This requires no boundedness hypothesis on the observable.
-/

namespace FromAxioms.LatticeEvolution

open QuantumField DiagonalEnergy FockMotion CompletedFock MvPolynomial Complex Matrix
noncomputable section

variable {M : Type*} [Fintype M] (ω : M → ℝ)

def evolve (t : ℝ) : Module.End ℂ (Fock M) :=
  (basisMonomials M ℂ).constr ℂ fun s =>
    phase (t * (-level ω s)) • monomial s (1 : ℂ)

theorem evolve_monomial (t : ℝ) (s : M →₀ ℕ) (c : ℂ) :
    evolve ω t (monomial s c) = phase (t * (-level ω s)) • monomial s c := by
  have h : evolve ω t (monomial s 1) = phase (t * (-level ω s)) • monomial s 1 :=
    Module.Basis.constr_basis (basisMonomials M ℂ) ℂ
      (fun r => phase (t * (-level ω r)) • monomial r (1 : ℂ)) s
  have he : monomial s c = c • monomial s (1 : ℂ) := by
    simp [smul_monomial]
  rw [he, map_smul, h, smul_comm]

theorem preserves (t : ℝ) (f : Fock M) :
    flow (level ω) t (embed f) = embed (evolve ω t f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial s c =>
    rw [evolve_monomial, map_smul, monomial_ket, on_ket]

theorem reverse_time (t : ℝ) (f : Fock M) :
    evolve ω (-t) (evolve ω t f) = f := by
  apply CompletedFock.injective
  rw [← preserves, ← preserves, ← add_time, neg_add_cancel, zero_time]

theorem backward (f : Fock M) (t : ℝ) :
    HasDerivAt (fun u => flow (level ω) (-u) (embed f))
      (I • flow (level ω) (-t) (embed (algebraic ω f))) t := by
  have h := (schrodinger (level ω) ⟨embed f, finite_energy ω f⟩ (-t)).scomp t
    (hasDerivAt_id' t).neg
  rw [extends_polynomials, neg_one_smul, neg_smul, neg_neg] at h
  exact h

/-- U(−t) A U(t), applied to one vector of the common invariant domain. -/
def observable (A : Module.End ℂ (Fock M)) (f : Fock M) (t : ℝ) : Hilbert M :=
  flow (level ω) (-t) (embed (A (evolve ω t f)))

theorem heisenberg (A : Module.End ℂ (Fock M)) (f : Fock M) (t : ℝ) :
    HasDerivAt (observable ω A f) (observable ω (rate (algebraic ω) A) f t) t := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb =>
    unfold observable at ha hb ⊢
    simpa only [map_add] using ha.fun_add hb
  | monomial s c =>
    have h := (phase_derivative ((hasDerivAt_id' t).mul_const (-level ω s))).fun_smul
      (backward ω (A (monomial s c)) t)
    unfold observable
    simp only [evolve_monomial, map_smul]
    apply h.congr_deriv
    simp only [rate, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, algebraic,
      fock_energy_monomial, map_smul, map_sub, one_mul, ofReal_neg]
    module

/-- The lattice equation is a second derivative in the Hilbert norm, for
every finite-particle input, site and real time. -/
theorem real_time [DecidableEq M] (K : Matrix M M ℝ) (hK : K.PosDef)
    (O : Matrix M M ℝ) (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (hω : ∀ k, 0 < ω k) (hk : K = O * diagonal (fun k => ω k ^ 2) * Oᵀ)
    (f : Fock M) (x : M) (t : ℝ) :
    HasDerivAt (observable ω (siteQ O ω x) f) (observable ω (siteP O ω x) f t) t ∧
    HasDerivAt (deriv (observable ω (siteQ O ω x) f))
      (-∑ y, (K x y : ℂ) • observable ω (siteQ O ω y) f t) t := by
  have hs : ∀ x y, K x y = K y x := fun x y => by simpa using hK.isHermitian.apply y x
  have hqp := site_canonical O hO' ω hω
  have he : hamiltonian K (siteQ O ω) (siteP O ω) = algebraic ω :=
    site_hamiltonian K O hO hO' ω hω hk
  have hv := rate_position K _ _ (siteQ_comm O ω) hqp x
  have ha := rate_momentum K hs _ _ (siteP_comm O ω) hqp x
  rw [he] at hv ha
  have v : ∀ u, HasDerivAt (observable ω (siteQ O ω x) f)
      (observable ω (siteP O ω x) f u) u := by
    intro u
    rw [← hv]
    exact heisenberg ω _ _ _
  refine ⟨v t, ?_⟩
  rw [show deriv (observable ω (siteQ O ω x) f) = observable ω (siteP O ω x) f from
    funext fun u => (v u).deriv]
  apply (heisenberg ω (siteP O ω x) f t).congr_deriv
  rw [ha]
  simp only [observable, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_neg, map_sum, map_smul]

/-- For any positive stiffness, the self-adjoint Hamiltonian extends the
site Hamiltonian and generates a group preserving the finite-particle
domain. The field accelerated by that group obeys q″ = −Kq. -/
theorem lattice_dynamics [DecidableEq M] (K : Matrix M M ℝ) (hK : K.PosDef) :
    ∃ (O : Matrix M M ℝ) (ν : M → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 < ν k) ∧
      K = O * diagonal (fun k => ν k ^ 2) * Oᵀ ∧
      Dense (LinearMap.range (embed (M := M)) : Set (Hilbert M)) ∧
      IsSelfAdjoint (H ν) ∧
      (∀ f, H ν ⟨embed f, finite_energy ν f⟩ =
        embed (hamiltonian K (siteQ O ν) (siteP O ν) f)) ∧
      (∀ f, Continuous (fun t => flow (level ν) t f)) ∧
      (∀ (f : (H ν).domain) (t : ℝ), HasDerivAt (fun u => flow (level ν) u f.val)
        (-I • flow (level ν) t (H ν f)) t) ∧
      (∀ t f, flow (level ν) t (embed f) = embed (evolve ν t f)) ∧
      ∀ (f : Fock M) (x : M) (t : ℝ),
        HasDerivAt (observable ν (siteQ O ν x) f) (observable ν (siteP O ν x) f t) t ∧
        HasDerivAt (deriv (observable ν (siteQ O ν x) f))
          (-∑ y, (K x y : ℂ) • observable ν (siteQ O ν y) f t) t := by
  obtain ⟨O, ν, hO, hO', hν, hk⟩ := normal_modes_exist K hK
  refine ⟨O, ν, hO, hO', hν, hk, dense_particles, self_adjoint _, ?_,
    strong_continuity _, schrodinger _, preserves ν, real_time ν K hK O hO hO' hν hk⟩
  rw [site_hamiltonian K O hO hO' ν hν hk]
  exact extends_polynomials ν

end
end FromAxioms.LatticeEvolution
