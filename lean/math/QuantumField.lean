import Mathlib
import math.Exchange
import math.Relativity
import math.Wigner

/-!
# A free quantum field on a finite lattice

In units ħ = c = 1, take the Heisenberg rule dO/dt = i(HO - OH) and the quadratic
Hamiltonian H = (Σ p² + Σ K q q)/2. The site operators satisfy [qₓ,pᵧ] = i δₓᵧ,
[qₓ,qᵧ] = [pₓ,pᵧ] = 0. The first results are conditional on those relations.
The later construction realizes them on complex polynomials.

## From the lattice to particles

* `lattice_klein_gordon` and `klein_gordon_on_a_ring` give the equation of motion by
  computing two commutators. A symmetric coupling gives q'' = -Kq.
* For positive definite K, `normal_modes_exist` and `hamiltonian_eq_modes` give a complete
  set of independent oscillators. Each contributes ω(a†a + 1/2) to H.
* In `quanta_energy`, `quanta_are_bosons` and `number_reads_count`, creating a list of quanta
  adds their energies. Reordering the list preserves the state. The number operator counts
  occurrences of a mode. That reordering changes nothing restates the hypothesis that two
  creation operators commute, which is assumed beside [a, a†] = 1.
* `fock_commutator` and `fock_quanta_ne_zero` check the oscillator rules and unrestricted
  occupation using differentiation and multiplication on polynomials. `fock_levels` classifies
  the eigenvalues. `fock_energy_floor`, `fock_vacuum_unique` and `finitely_many_levels_below`
  give the ground state and the finite number of occupation patterns under an energy cap.
* `lattice_fock_model` builds the q and p for every positive definite K. The change of basis
  recovers the very same oscillator operators, giving the exact eigenvalues of the site
  Hamiltonian. `two_site_modes` and `ring_fock_levels` apply this to concrete geometries.
  Their statements leave the frequencies ω unnamed. `lattice_fock_modes` states that
  K = O diag(ω²) Oᵀ, and `ring_field_spectrum` finds the ring frequencies
  √(m² + 4 sin²(πn/N)), which obey the lattice dispersion law (`ringFreqSq_eq_dispersion`).
* `fermiModel_rules` realizes the anticommutation relations on an exterior algebra. The
  fermionic rules are a separate choice of statistics. `exclusion` and `fermi_exchange`
  restate the hypothesis that two creation operators anticommute; `occupation_zero_or_one`
  also uses the rule {c, c†} = 1.
* `boson_exchange_sign` and `fermi_exchange_sign` compute the exchange sign on these models:
  `+1` for bosons, by `quanta_are_bosons`, and `-1` for fermions in two different modes, by
  `fermi_exchange`. The sign comes from those rules; `Exchange.exchange_sign` adds nothing
  there. The result that uses the exchange box to allow only these two rules is
  `Links.creation_rule_sign`.

## Waves and sources

* `lattice_dispersion`, `continuum_limit` and `continuum_error` treat a plane wave sampled
  at spacing a. The error in its squared frequency is at most k⁴a²/12. The limiting
  equation agrees with `Relativity.energy_momentum` and the 3+1 dimensional mass shell
  of `Wigner`, by `moving_body_solves_klein_gordon` and `shell_wave_solves_klein_gordon`.
* For positive mass, `slow_limit` bounds the correction to k²/(2m) by k⁴/(8m³).
  `schrodinger_plane_wave` gives the exact free wave equation for the quadratic energy.
  `slow_quantum_obeys_schrodinger` bounds the differential residual for the relativistic
  wave after removing its rest phase. `slow_packet_obeys_schrodinger` adds those
  errors over a finite sum of such waves.
* `sourced_hamiltonian` completes the square exactly for a prescribed static source J.
  The constant shift is -Jᵀ K⁻¹ J / 2. `two_source_energy` extracts the cross term.
  This is an identity between operators. `sourced_fock_levels` turns it into levels: on the
  field displaced by K⁻¹ J the sourced energy has exactly the free levels, each moved by
  -Jᵀ K⁻¹ J / 2, which `sourceEnergy_nonpos` shows is never positive.
* `ring_like_sources_attract` shows on a ring of N sites that the energy shared by two like
  sources is negative and rises as they move apart, up to half way around: an attraction.

## Scope

The oscillator model is algebraic Fock space on the finite-particle domain. Statements
about the spectrum here concern eigenvalues on polynomials. We do not claim a self-adjoint
operator on a completed Hilbert space. The continuum results concern specific solutions
and dispersion, without a construction of an interacting continuum field theory.
-/

namespace Theory.QuantumField

open Complex Matrix

/-! ## Rates of change -/

section Canonical

variable {R : Type*} [Ring R] [Algebra ℂ R]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The rate of change of a quantity `O` when the energy is `H`: `dO/dt = i (H O - O H)`. -/
def rate (H O : R) : R := I • (H * O - O * H)

/-- The map `a ↦ a c - c a`. It is linear, which lets a commutator pass through sums. -/
def commWith (c : R) : R →ₗ[ℂ] R := LinearMap.mulRight ℂ c - LinearMap.mulLeft ℂ c

/-- What `commWith` does. -/
theorem commWith_apply (c a : R) : commWith c a = a * c - c * a := by
  simp [commWith]

/-- The rate of change in terms of `commWith`. -/
theorem rate_eq (H O : R) : rate H O = I • commWith O H := by
  rw [rate, commWith_apply]

/-- **The energy of a field on a lattice.** Each site `x` carries the value `q x` of the
field and its partner `p x`. The matrix `K` says how strongly neighboring values pull on each
other. The energy is `1/2 Σ p² + 1/2 Σ K q q`. -/
noncomputable def hamiltonian (K : Matrix X X ℝ) (q p : X → R) : R :=
  (1 / 2 : ℂ) • ∑ x, p x * p x + (1 / 2 : ℂ) • ∑ x, ∑ y, (K x y : ℂ) • (q x * q y)

/-- **The field changes at the rate of its partner.** From the canonical rule alone,
`dq/dt = p` at every site. -/
theorem rate_position (K : Matrix X X ℝ) (q p : X → R)
    (hqq : ∀ x y, q x * q y = q y * q x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (x : X) :
    rate (hamiltonian K q p) (q x) = p x := by
  have h1 : ∀ y, commWith (q x) (p y * p y) = if x = y then (-(2 * I)) • p y else 0 := by
    intro y
    have e : commWith (q x) (p y * p y)
        = -(p y * (q x * p y - p y * q x)) - (q x * p y - p y * q x) * p y := by
      rw [commWith_apply]
      noncomm_ring
    rw [e, hqp x y]
    split_ifs with hxy
    · rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    · simp
  have h2 : ∀ y z, commWith (q x) (q y * q z) = 0 := by
    intro y z
    rw [commWith_apply, mul_assoc, hqq z x, ← mul_assoc, hqq y x, mul_assoc, sub_self]
  rw [rate_eq, hamiltonian, map_add, map_smul, map_smul, map_sum, map_sum]
  simp only [map_sum, map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
  have hI : I * (1 / 2 * -(2 * I)) = 1 := by
    have h := Complex.I_mul_I
    linear_combination -h
  rw [hI, one_smul]

/-- **The partner changes at the rate set by the neighbors.** From the canonical rule alone,
`dp/dt = -K q`. -/
theorem rate_momentum (K : Matrix X X ℝ) (hK : ∀ x y, K x y = K y x) (q p : X → R)
    (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (x : X) :
    rate (hamiltonian K q p) (p x) = -∑ y, (K x y : ℂ) • q y := by
  have h1 : ∀ y, commWith (p x) (p y * p y) = 0 := by
    intro y
    rw [commWith_apply, mul_assoc, hpp y x, ← mul_assoc, hpp y x, mul_assoc, sub_self]
  have h2 : ∀ y z, commWith (p x) (q y * q z)
      = (if z = x then I • q y else 0) + (if y = x then I • q z else 0) := by
    intro y z
    have e : commWith (p x) (q y * q z)
        = q y * (q z * p x - p x * q z) + (q y * p x - p x * q y) * q z := by
      rw [commWith_apply]
      noncomm_ring
    rw [e, hqp z x, hqp y x]
    split_ifs <;> simp
  have hsum : ∑ y, ∑ z, (K y z : ℂ) • commWith (p x) (q y * q z)
      = (2 * I) • ∑ y, (K x y : ℂ) • q y := by
    simp only [h2, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
    rw [Finset.sum_comm (f := fun y z => if y = x then (K y z : ℂ) • I • q z else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hK y x]
    module
  rw [rate_eq, hamiltonian, map_add, map_smul, map_smul, map_sum, map_sum]
  simp only [map_sum, map_smul, h1, hsum, smul_zero, Finset.sum_const_zero, zero_add, smul_smul]
  have hI : I * (1 / 2 * (2 * I)) = -1 := by
    have h := Complex.I_mul_I
    linear_combination h
  rw [hI, neg_one_smul]

/-- **The wave equation on a lattice.** Taking the rate of change twice gives `q'' = -K q`.
With `K = m² - Laplacian` this is the Klein-Gordon equation, with differences between
neighboring sites in place of derivatives. -/
theorem lattice_klein_gordon (K : Matrix X X ℝ) (hK : ∀ x y, K x y = K y x) (q p : X → R)
    (hqq : ∀ x y, q x * q y = q y * q x) (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (x : X) :
    rate (hamiltonian K q p) (rate (hamiltonian K q p) (q x)) = -∑ y, (K x y : ℂ) • q y := by
  rw [rate_position K q p hqq hqp x, rate_momentum K hK q p hpp hqp x]

/-! ## A ring of sites -/

/-- **The coupling on a ring of `N` sites.** Each site is tied to its two neighbors, and
`m` is the mass. The matrix is `m² - Laplacian`, where the Laplacian of a function `f` at
`x` is `f (x + 1) + f (x - 1) - 2 f x`. -/
def ringK (N : ℕ) [NeZero N] (m : ℝ) : Matrix (ZMod N) (ZMod N) ℝ := fun x y =>
  (if y = x then m ^ 2 + 2 else 0) - (if y = x + 1 then 1 else 0) - (if y = x - 1 then 1 else 0)

/-- The coupling on a ring is symmetric. -/
theorem ringK_symm (N : ℕ) [NeZero N] (m : ℝ) (x y : ZMod N) :
    ringK N m x y = ringK N m y x := by
  have h1 : (y = x + 1) ↔ (x = y - 1) := ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have h2 : (y = x - 1) ↔ (x = y + 1) := ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have h3 : (y = x) ↔ (x = y) := eq_comm
  simp only [ringK, h1, h2, h3]
  ring

/-- **The Klein-Gordon equation on a ring of sites.** The field at each site obeys
`q'' = q (x + 1) + q (x - 1) - 2 q x - m² q x`. The first three terms are the second
difference, which becomes the second derivative when the sites are close together. -/
theorem klein_gordon_on_a_ring (N : ℕ) [NeZero N] (m : ℝ) (q p : ZMod N → R)
    (hqq : ∀ x y, q x * q y = q y * q x) (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (x : ZMod N) :
    rate (hamiltonian (ringK N m) q p) (rate (hamiltonian (ringK N m) q p) (q x))
      = q (x + 1) + q (x - 1) - (2 : ℂ) • q x - ((m : ℂ) ^ 2) • q x := by
  rw [lattice_klein_gordon (ringK N m) (ringK_symm N m) q p hqq hpp hqp x]
  have h : ∀ y, ((ringK N m x y : ℝ) : ℂ) • q y
      = (if y = x then ((m : ℂ) ^ 2 + 2) • q y else 0) - (if y = x + 1 then q y else 0)
        - (if y = x - 1 then q y else 0) := by
    intro y
    simp only [ringK]
    split_ifs <;> push_cast <;> module
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  module

end Canonical

/-! ## Normal modes

A change of coordinates turns the field into independent oscillators. -/

section Modes

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The commutator of two sums, term by term. -/
theorem sum_smul_commutator {Y Z : Type*} [Fintype Y] [Fintype Z] (c : Y → ℂ) (d : Z → ℂ)
    (u : Y → R) (v : Z → R) :
    (∑ y, c y • u y) * (∑ z, d z • v z) - (∑ z, d z • v z) * (∑ y, c y • u y)
      = ∑ y, ∑ z, (c y * d z) • (u y * v z - v z * u y) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun z y => d z • v z * c y • u y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
  rw [mul_comm (d z) (c y)]

/-- The commutator of two combinations of two pairs. -/
theorem commutator_of_combinations (Q₁ P₁ Q₂ P₂ : R) (a₁ b₁ a₂ b₂ : ℂ) :
    (a₁ • Q₁ + b₁ • P₁) * (a₂ • Q₂ + b₂ • P₂) - (a₂ • Q₂ + b₂ • P₂) * (a₁ • Q₁ + b₁ • P₁)
      = (a₁ * a₂) • (Q₁ * Q₂ - Q₂ * Q₁) + (a₁ * b₂) • (Q₁ * P₂ - P₂ * Q₁)
        - (b₁ * a₂) • (Q₂ * P₁ - P₁ * Q₂) + (b₁ * b₂) • (P₁ * P₂ - P₂ * P₁) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- **One oscillator.** If `Q P - P Q = i`, then `a = α Q + i β P` and `a† = α Q - i β P`
multiply to `a† a = α² Q² + β² P² - α β`. -/
theorem ladder_product (Q P : R) (α β : ℂ) (h : Q * P - P * Q = I • (1 : R)) :
    (α • Q + (-(I * β)) • P) * (α • Q + (I * β) • P)
      = (α * α) • (Q * Q) + (β * β) • (P * P) - (α * β) • (1 : R) := by
  have h1 : Q * P = P * Q + I • 1 := eq_add_of_sub_eq' h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, smul_add, smul_smul]
  match_scalars
  · ring
  · ring
  · linear_combination (α * β) * Complex.I_mul_I
  · linear_combination (-(β * β)) * Complex.I_mul_I

/-- **A normal coordinate.** The values `u x` at the sites, weighted by column `k` of the
matrix `O`. Each column of `O` is the shape of one wave on the lattice. -/
def normal {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (u : X → R) (k : M) : R :=
  ∑ x, (O x k : ℂ) • u x

/-- Normal coordinates of the field and of its partner obey the canonical rule again. -/
theorem normal_commutator {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (q p : X → R)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k l : M) :
    normal O q k * normal O p l - normal O p l * normal O q k
      = if k = l then I • (1 : R) else 0 := by
  have hO' : ∑ x, (O x k : ℂ) * (O x l : ℂ) = if k = l then 1 else 0 := by
    have h := congrFun (congrFun hO k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h2
    rw [h2]
    split_ifs <;> simp
  unfold normal
  rw [sum_smul_commutator]
  simp only [hqp, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, hO']
  split_ifs <;> simp

/-- Normal coordinates of commuting quantities commute. -/
theorem normal_comm {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (u : X → R)
    (hu : ∀ x y, u x * u y = u y * u x) (k l : M) :
    normal O u k * normal O u l = normal O u l * normal O u k := by
  have h0 : ∀ x y, u x * u y - u y * u x = 0 := fun x y => sub_eq_zero.2 (hu x y)
  refine sub_eq_zero.1 ?_
  unfold normal
  rw [sum_smul_commutator]
  simp only [h0, smul_zero, Finset.sum_const_zero]

/-- A weighted sum of squares of normal coordinates, written back in terms of the sites. -/
theorem sum_normal_mul {X M : Type*} [Fintype X] [Fintype M] (O : Matrix X M ℝ) (w : M → ℂ)
    (u : X → R) :
    ∑ k, w k • (normal O u k * normal O u k)
      = ∑ x, ∑ y, (∑ k, (O x k : ℂ) * w k * (O y k : ℂ)) • (u x * u y) := by
  unfold normal
  simp only [Finset.sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.smul_sum,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

/-- **The lowering operator of mode `k`.** It removes one quantum of that mode. -/
noncomputable def lower {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (ω : M → ℝ)
    (q p : X → R) (k : M) : R :=
  ∑ x, (O x k : ℂ) • (((√(ω k / 2) : ℝ) : ℂ) • q x + (I / ((√(2 * ω k) : ℝ) : ℂ)) • p x)

/-- **The raising operator of mode `k`.** It adds one quantum of that mode. -/
noncomputable def raise {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (ω : M → ℝ)
    (q p : X → R) (k : M) : R :=
  ∑ x, (O x k : ℂ) • (((√(ω k / 2) : ℝ) : ℂ) • q x - (I / ((√(2 * ω k) : ℝ) : ℂ)) • p x)

/-- The lowering operator in terms of normal coordinates. -/
theorem lower_eq {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (ω : M → ℝ) (q p : X → R)
    (k : M) :
    lower O ω q p k = ((√(ω k / 2) : ℝ) : ℂ) • normal O q k
      + (I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) • normal O p k := by
  unfold lower normal
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  module

/-- The raising operator in terms of normal coordinates. -/
theorem raise_eq {X M : Type*} [Fintype X] (O : Matrix X M ℝ) (ω : M → ℝ) (q p : X → R)
    (k : M) :
    raise O ω q p k = ((√(ω k / 2) : ℝ) : ℂ) • normal O q k
      + (-(I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹)) • normal O p k := by
  unfold raise normal
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  module

/-- The square roots in the mode operators, multiplied out. -/
theorem mode_scalars (w : ℝ) (hw : 0 < w) :
    √(w / 2) * (√(2 * w))⁻¹ = 1 / 2 ∧ √(w / 2) * √(w / 2) = w / 2
      ∧ (√(2 * w))⁻¹ * (√(2 * w))⁻¹ = 1 / (2 * w) := by
  have h : 2 * w = 2 ^ 2 * (w / 2) := by ring
  have h2 : √(2 * w) = 2 * √(w / 2) := by
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h3 : √(w / 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  refine ⟨?_, Real.mul_self_sqrt (by positivity), ?_⟩
  · rw [h2]
    field_simp
  · rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]

/-- The same facts about the square roots, as complex numbers. -/
theorem mode_scalars_complex (w : ℝ) (hw : 0 < w) :
    ((√(w / 2) : ℝ) : ℂ) * ((√(2 * w) : ℝ) : ℂ)⁻¹ = 1 / 2
      ∧ ((√(w / 2) : ℝ) : ℂ) * ((√(w / 2) : ℝ) : ℂ) = (w : ℂ) / 2
      ∧ ((√(2 * w) : ℝ) : ℂ)⁻¹ * ((√(2 * w) : ℝ) : ℂ)⁻¹ = 1 / (2 * (w : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := mode_scalars w hw
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h1]
    norm_num
  · rw [← Complex.ofReal_mul, h2]
    norm_num
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h3]
    norm_num

/-- **Each mode is an oscillator.** The lowering and raising operators of the modes obey
`a a† - a† a = 1` for the same mode and `0` for different modes. -/
theorem mode_commutator {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k)
    (q p : X → R) (hqq : ∀ x y, q x * q y = q y * q x) (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k l : M) :
    lower O ω q p k * raise O ω q p l - raise O ω q p l * lower O ω q p k
      = if k = l then 1 else 0 := by
  rw [lower_eq, raise_eq, commutator_of_combinations, normal_commutator O hO q p hqp k l,
    normal_commutator O hO q p hqp l k, normal_comm O q hqq k l, normal_comm O p hpp k l,
    sub_self, sub_self, smul_zero, smul_zero, zero_add, add_zero]
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨hαβ, -, -⟩ := mode_scalars_complex (ω k) (hω k)
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, smul_smul, ← sub_smul]
    generalize ((√(ω k / 2) : ℝ) : ℂ) = α at hαβ ⊢
    generalize ((√(2 * ω k) : ℝ) : ℂ)⁻¹ = β at hαβ ⊢
    have hs : α * -(I * β) * I - I * β * α * I = 1 := by
      linear_combination (2 : ℂ) * hαβ - (2 * α * β) * Complex.I_mul_I
    rw [hs, one_smul]
  · rw [ite_eq_right hkl, ite_eq_right hkl, ite_eq_right (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

/-- The lowering operators of the modes commute with each other. -/
theorem lower_comm {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ)
    (q p : X → R) (hqq : ∀ x y, q x * q y = q y * q x) (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k l : M) :
    lower O ω q p k * lower O ω q p l = lower O ω q p l * lower O ω q p k := by
  refine sub_eq_zero.1 ?_
  rw [lower_eq, lower_eq, commutator_of_combinations, normal_commutator O hO q p hqp k l,
    normal_commutator O hO q p hqp l k, normal_comm O q hqq k l, normal_comm O p hpp k l,
    sub_self, sub_self, smul_zero, smul_zero, zero_add, add_zero]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, smul_smul, smul_smul, ← sub_smul]
    have hs : ((√(ω k / 2) : ℝ) : ℂ) * (I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * I
        - I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹ * ((√(ω k / 2) : ℝ) : ℂ) * I = 0 := by ring
    rw [hs, zero_smul]
  · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

/-- The raising operators of the modes commute with each other. -/
theorem raise_comm {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ)
    (q p : X → R) (hqq : ∀ x y, q x * q y = q y * q x) (hpp : ∀ x y, p x * p y = p y * p x)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k l : M) :
    raise O ω q p k * raise O ω q p l = raise O ω q p l * raise O ω q p k := by
  refine sub_eq_zero.1 ?_
  rw [raise_eq, raise_eq, commutator_of_combinations, normal_commutator O hO q p hqp k l,
    normal_commutator O hO q p hqp l k, normal_comm O q hqq k l, normal_comm O p hpp k l,
    sub_self, sub_self, smul_zero, smul_zero, zero_add, add_zero]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, smul_smul, smul_smul, ← sub_smul]
    have hs : ((√(ω k / 2) : ℝ) : ℂ) * -(I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * I
        - -(I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * ((√(ω k / 2) : ℝ) : ℂ) * I = 0 := by ring
    rw [hs, zero_smul]
  · rw [ite_eq_right hkl, ite_eq_right (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

/-- The energy of one mode, in normal coordinates: `ω (a† a + 1/2) = (ω² Q² + P²) / 2`. -/
theorem raise_mul_lower {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (q p : X → R)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k : M) :
    (ω k : ℂ) • (raise O ω q p k * lower O ω q p k + (1 / 2 : ℂ) • 1)
      = ((ω k : ℂ) ^ 2 / 2) • (normal O q k * normal O q k)
        + (1 / 2 : ℂ) • (normal O p k * normal O p k) := by
  have hc := normal_commutator O hO q p hqp k k
  rw [ite_eq_left rfl] at hc
  obtain ⟨hαβ, hαα, hββ⟩ := mode_scalars_complex (ω k) (hω k)
  have hω0 : (ω k : ℂ) ≠ 0 := by exact_mod_cast (hω k).ne'
  rw [raise_eq, lower_eq, ladder_product _ _ _ _ hc, hαβ, hαα, hββ]
  match_scalars
  · ring
  · field_simp
  · ring

/-- **The field is a set of independent oscillators.** Suppose the columns of `O` are the
waves of the lattice: `O` is orthogonal and `K = O diag(ω²) Oᵀ`. Then the energy is
`H = Σ ω (a† a + 1/2)`, one term for each wave. The `1/2` is the energy that each oscillator
keeps even when it holds no quantum. -/
theorem hamiltonian_eq_modes {X M : Type*} [Fintype X] [DecidableEq X] [Fintype M]
    [DecidableEq M] (K : Matrix X X ℝ) (O : Matrix X M ℝ) (hO : Oᵀ * O = 1)
    (hO' : O * Oᵀ = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k)
    (hK : K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ) (q p : X → R)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) :
    hamiltonian K q p
      = ∑ k, (ω k : ℂ) • (raise O ω q p k * lower O ω q p k + (1 / 2 : ℂ) • 1) := by
  have hKK : ∀ x y, ∑ k, (O x k : ℂ) * ((ω k : ℂ) ^ 2 / 2) * (O y k : ℂ)
      = (1 / 2 : ℂ) * (K x y : ℂ) := by
    intro x y
    have h : K x y = ∑ k, O x k * ω k ^ 2 * O y k := by
      rw [hK]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [h]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hOO : ∀ x y, ∑ k, (O x k : ℂ) * (1 / 2) * (O y k : ℂ) = if x = y then 1 / 2 else 0 := by
    intro x y
    have h := congrFun (congrFun hO' x) y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have h2 : ∑ k, (O x k : ℂ) * (O y k : ℂ) = if x = y then 1 else 0 := by
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) h
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h3
      rw [h3]
      split_ifs <;> simp
    calc ∑ k, (O x k : ℂ) * (1 / 2) * (O y k : ℂ)
        = (1 / 2) * ∑ k, (O x k : ℂ) * (O y k : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = if x = y then 1 / 2 else 0 := by
          rw [h2]
          split_ifs <;> simp
  unfold hamiltonian
  simp only [raise_mul_lower O hO ω hω q p hqp, Finset.sum_add_distrib]
  rw [sum_normal_mul O (fun k => (ω k : ℂ) ^ 2 / 2) q, sum_normal_mul O (fun _ => (1 / 2 : ℂ)) p]
  simp only [hKK, hOO, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul,
    Finset.smul_sum]
  rw [add_comm]

/-- **The waves exist.** For every positive definite coupling K the spectral theorem gives
an orthogonal O and positive ω with K = O diag(ω²) Oᵀ. -/
theorem normal_modes_exist {X : Type*} [Fintype X] [DecidableEq X] (K : Matrix X X ℝ)
    (hK : K.PosDef) :
    ∃ (O : Matrix X X ℝ) (ω : X → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 < ω k) ∧
      K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ := by
  have hH := hK.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix X X ℝ), fun k => √(hH.eigenvalues k), ?_, ?_, ?_, ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  · intro k
    exact Real.sqrt_pos.2 (hK.eigenvalues_pos k)
  · have h := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at h
    have e : (fun k => √(hH.eigenvalues k) ^ 2) = hH.eigenvalues := by
      funext k
      exact Real.sq_sqrt (hK.eigenvalues_pos k).le
    have e2 : (RCLike.ofReal ∘ hH.eigenvalues : X → ℝ) = hH.eigenvalues := by
      funext k
      simp
    rw [e2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [e]
    exact h

end Modes

/-! ## Fixed sources and the force between them -/

section Sources

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The field measured from a new resting value `c x` at each site. -/
def shifted {X : Type*} (q : X → R) (c : X → ℝ) (x : X) : R := q x - (c x : ℂ) • 1

/-- Shifting the field by numbers keeps the canonical rule. -/
theorem shifted_canonical {X : Type*} [DecidableEq X] (q p : X → R) (c : X → ℝ)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (x y : X) :
    shifted q c x * p y - p y * shifted q c x = if x = y then I • (1 : R) else 0 := by
  rw [← hqp x y]
  simp only [shifted, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  abel

/-- Shifting the field by numbers keeps the values at different sites commuting. -/
theorem shifted_comm {X : Type*} (q : X → R) (c : X → ℝ) (hqq : ∀ x y, q x * q y = q y * q x)
    (x y : X) : shifted q c x * shifted q c y = shifted q c y * shifted q c x := by
  simp only [shifted, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    hqq x y]
  module

/-- The energy that a set of fixed sources `J` gains or loses, when `G` is the inverse of
the coupling `K`: minus one half of `J G J`. -/
noncomputable def sourceEnergy {X : Type*} [Fintype X] (G : Matrix X X ℝ) (J : X → ℝ) : ℝ :=
  -(1 / 2 * (J ⬝ᵥ G *ᵥ J))

/-- **Fixed sources shift the field.** Add the term `-Σ J q` to the energy: a source of
strength `J x` sits at each site and pulls on the field. Let `G` be the inverse of `K`. Then
the new energy is the old energy written for the shifted field `q - G J`, plus the number
`sourceEnergy G J`. Nothing is neglected.

This is an identity between operators. It says nothing yet about energy levels: in the model
of `lattice_fock_model` the sourced energy has no eigenvector when `J ≠ 0`, by a degree
argument that is not formalized here. The levels are in
`sourced_fock_levels`, which uses the displaced field, and the sign of `sourceEnergy G J` is
in `sourceEnergy_nonpos`. -/
theorem sourced_hamiltonian {X : Type*} [Fintype X] [DecidableEq X] (K : Matrix X X ℝ)
    (hK : ∀ x y, K x y = K y x) (G : Matrix X X ℝ) (hG : K * G = 1) (J : X → ℝ)
    (q p : X → R) :
    hamiltonian K q p - ∑ x, (J x : ℂ) • q x
      = hamiltonian K (shifted q (G *ᵥ J)) p + ((sourceEnergy G J : ℝ) : ℂ) • 1 := by
  have hKG : K *ᵥ (G *ᵥ J) = J := by
    rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
  have hc1 : ∀ x, ∑ y, (K x y : ℂ) * ((G *ᵥ J) y : ℂ) = (J x : ℂ) := by
    intro x
    have h := congrFun hKG x
    simp only [Matrix.mulVec, dotProduct] at h
    exact_mod_cast h
  have hc2 : ∀ y, ∑ x, (K x y : ℂ) * ((G *ᵥ J) x : ℂ) = (J y : ℂ) := by
    intro y
    rw [← hc1 y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hK x y]
  have hexp : ∀ x y, (K x y : ℂ) • (shifted q (G *ᵥ J) x * shifted q (G *ᵥ J) y)
      = (K x y : ℂ) • (q x * q y) - ((K x y : ℂ) * ((G *ᵥ J) y : ℂ)) • q x
        - ((K x y : ℂ) * ((G *ᵥ J) x : ℂ)) • q y
        + (((G *ᵥ J) x : ℂ) * ((K x y : ℂ) * ((G *ᵥ J) y : ℂ))) • (1 : R) := by
    intro x y
    simp only [shifted, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have s1 : ∑ x, ∑ y, ((K x y : ℂ) * ((G *ᵥ J) y : ℂ)) • q x = ∑ x, (J x : ℂ) • q x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_smul, hc1 x]
  have s2 : ∑ x, ∑ y, ((K x y : ℂ) * ((G *ᵥ J) x : ℂ)) • q y = ∑ y, (J y : ℂ) • q y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_smul, hc2 y]
  have s3 : ∑ x, ∑ y, (((G *ᵥ J) x : ℂ) * ((K x y : ℂ) * ((G *ᵥ J) y : ℂ))) • (1 : R)
      = ((J ⬝ᵥ G *ᵥ J : ℝ) : ℂ) • (1 : R) := by
    have h : ∀ x, ∑ y, (((G *ᵥ J) x : ℂ) * ((K x y : ℂ) * ((G *ᵥ J) y : ℂ))) • (1 : R)
        = (((G *ᵥ J) x : ℂ) * (J x : ℂ)) • (1 : R) := by
      intro x
      rw [← Finset.sum_smul, ← Finset.mul_sum, hc1 x]
    simp only [h]
    rw [← Finset.sum_smul]
    congr 1
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  unfold hamiltonian sourceEnergy
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3]
  push_cast
  module

/-- **With sources, the field is still a set of independent oscillators.** The shifted
operators obey the same relations, with a constant `sourceEnergy G J` added to H. Like
`sourced_hamiltonian` this is an operator identity; `sourced_fock_levels` gives the levels. -/
theorem sourced_hamiltonian_eq_modes {X M : Type*} [Fintype X] [DecidableEq X] [Fintype M]
    [DecidableEq M] (K : Matrix X X ℝ) (hKs : ∀ x y, K x y = K y x) (G : Matrix X X ℝ)
    (hG : K * G = 1) (J : X → ℝ) (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (hK : K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ)
    (q p : X → R)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) :
    hamiltonian K q p - ∑ x, (J x : ℂ) • q x
      = ∑ k, (ω k : ℂ) • (raise O ω (shifted q (G *ᵥ J)) p k
            * lower O ω (shifted q (G *ᵥ J)) p k + (1 / 2 : ℂ) • 1)
        + ((sourceEnergy G J : ℝ) : ℂ) • 1 := by
  rw [sourced_hamiltonian K hKs G hG J q p,
    hamiltonian_eq_modes K O hO hO' ω hω hK (shifted q (G *ᵥ J)) p
      (shifted_canonical q p (G *ᵥ J) hqp)]

/-- The inverse of a symmetric coupling is symmetric. -/
theorem green_symm {X : Type*} [Fintype X] [DecidableEq X] (K G : Matrix X X ℝ)
    (hK : ∀ x y, K x y = K y x) (hG : K * G = 1) (x y : X) : G x y = G y x := by
  have hKt : Kᵀ = K := Matrix.ext fun a b => hK b a
  have h1 : Gᵀ * K = 1 := by
    have h := congrArg Matrix.transpose hG
    rwa [Matrix.transpose_mul, hKt, Matrix.transpose_one] at h
  have h2 : Gᵀ = G := by
    calc Gᵀ = Gᵀ * (K * G) := by rw [hG, Matrix.mul_one]
      _ = Gᵀ * K * G := by rw [Matrix.mul_assoc]
      _ = G := by rw [h1, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 y) x
  rwa [Matrix.transpose_apply] at h3

/-- Two point sources: strength `g₁` at site `x` and strength `g₂` at site `y`. -/
def twoSources {X : Type*} [DecidableEq X] (x y : X) (g₁ g₂ : ℝ) : X → ℝ := fun z =>
  (if z = x then g₁ else 0) + (if z = y then g₂ else 0)

/-- **The energy of two sources.** It is the energy of each source alone, plus a part that
needs both: `-g₁ g₂ G x y`. That part is the potential energy between the two sources. The
field carries the force. -/
theorem two_source_energy {X : Type*} [Fintype X] [DecidableEq X] (K G : Matrix X X ℝ)
    (hK : ∀ x y, K x y = K y x) (hG : K * G = 1) (x y : X) (g₁ g₂ : ℝ) :
    sourceEnergy G (twoSources x y g₁ g₂)
      = sourceEnergy G (twoSources x y g₁ 0) + sourceEnergy G (twoSources x y 0 g₂)
        - g₁ * g₂ * G x y := by
  have hs := green_symm K G hK hG y x
  simp only [sourceEnergy, twoSources, dotProduct, Matrix.mulVec, mul_add, add_mul,
    Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, add_zero, zero_add]
  rw [hs]
  ring

/-- The smallest lattice: two sites tied to each other, with mass `m`. -/
def twoSiteK (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![m ^ 2 + 1, -1; -1, m ^ 2 + 1]

/-- The inverse of the coupling of the two-site lattice. -/
noncomputable def twoSiteG (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (m ^ 2 * (m ^ 2 + 2))) • !![m ^ 2 + 1, 1; 1, m ^ 2 + 1]

/-- The coupling of the two-site lattice is symmetric. -/
theorem twoSiteK_symm (m : ℝ) (x y : Fin 2) : twoSiteK m x y = twoSiteK m y x := by
  fin_cases x <;> fin_cases y <;> simp [twoSiteK]

/-- `twoSiteG` really is the inverse of `twoSiteK`. -/
theorem twoSite_inverse (m : ℝ) (hm : m ≠ 0) : twoSiteK m * twoSiteG m = 1 := by
  have h : m ^ 2 * (m ^ 2 + 2) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoSiteK, twoSiteG, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The part of the inverse that joins the two sites is positive. -/
theorem twoSite_green_pos (m : ℝ) (hm : m ≠ 0) : 0 < twoSiteG m 0 1 := by
  simp only [twoSiteG, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_one]
  positivity

/-- **Like sources have negative interaction energy.** On the two-site lattice, two sources
of the same sign have less energy together than the sum of their individual energies. The
two-site lattice has a single distance, so this shows a lower energy, not a force. The name is
kept for compatibility. That the shared energy rises with distance, so that like sources
attract, is `ring_like_sources_attract`. -/
theorem like_sources_attract (m : ℝ) (hm : m ≠ 0) (g₁ g₂ : ℝ) (hg : 0 < g₁ * g₂) :
    sourceEnergy (twoSiteG m) (twoSources 0 1 g₁ g₂)
      < sourceEnergy (twoSiteG m) (twoSources 0 1 g₁ 0)
        + sourceEnergy (twoSiteG m) (twoSources 0 1 0 g₂) := by
  rw [two_source_energy (twoSiteK m) (twoSiteG m) (twoSiteK_symm m) (twoSite_inverse m hm)]
  have h := mul_pos hg (twoSite_green_pos m hm)
  linarith

end Sources

/-! ## Quanta are identical particles -/

section Quanta

variable {R : Type*} [Ring R] {M : Type*}

/-- **The energy of a set of oscillators.** One term `ω (a† a + 1/2)` for each mode. This is
the right side of `hamiltonian_eq_modes`. -/
noncomputable def modeEnergy [Algebra ℂ R] [Fintype M] (ω : M → ℝ) (a ad : M → R) : R :=
  ∑ k, (ω k : ℂ) • (ad k * a k + (1 / 2 : ℂ) • 1)

/-- The number of quanta in mode `k`, as an operator: `a† a`. -/
def number (a ad : M → R) (k : M) : R := ad k * a k

/-- Raising mode `j` moves the count of mode `k` by one if `k = j`, and not at all if not. -/
theorem number_commutator_raise [DecidableEq M] (a ad : M → R)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (hadd : ∀ k l, ad k * ad l = ad l * ad k) (k j : M) :
    number a ad k * ad j - ad j * number a ad k = if k = j then ad j else 0 := by
  have e : number a ad k * ad j - ad j * number a ad k
      = ad k * (a k * ad j - ad j * a k) + (ad k * ad j - ad j * ad k) * a k := by
    unfold number
    noncomm_ring
  rw [e, hcomm k j, hadd k j, sub_self, zero_mul, add_zero]
  split_ifs with h
  · rw [mul_one, h]
  · rw [mul_zero]

/-- Lowering mode `j` moves the count of mode `k` down by one if `k = j`. -/
theorem number_commutator_lower [DecidableEq M] (a ad : M → R)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (haa : ∀ k l, a k * a l = a l * a k) (k j : M) :
    number a ad k * a j - a j * number a ad k = if k = j then -a j else 0 := by
  have e : number a ad k * a j - a j * number a ad k
      = -((a j * ad k - ad k * a j) * a k) + ad k * (a k * a j - a j * a k) := by
    unfold number
    noncomm_ring
  rw [e, hcomm j k, haa k j, sub_self, mul_zero, add_zero]
  split_ifs with h1 h2 h2
  · rw [one_mul, h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [zero_mul, neg_zero]

/-- The energy in terms of the counts. -/
theorem modeEnergy_eq [Algebra ℂ R] [Fintype M] (ω : M → ℝ) (a ad : M → R) :
    modeEnergy ω a ad = ∑ k, (ω k : ℂ) • number a ad k + (∑ k, (ω k : ℂ) / 2) • (1 : R) := by
  unfold modeEnergy number
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

/-- **Raising a mode adds its energy.** `H a† - a† H = ω a†`. -/
theorem energy_commutator_raise [Algebra ℂ R] [Fintype M] [DecidableEq M] (ω : M → ℝ)
    (a ad : M → R)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (hadd : ∀ k l, ad k * ad l = ad l * ad k) (j : M) :
    modeEnergy ω a ad * ad j - ad j * modeEnergy ω a ad = (ω j : ℂ) • ad j := by
  rw [modeEnergy_eq]
  have e : (∑ k, (ω k : ℂ) • number a ad k + (∑ k, (ω k : ℂ) / 2) • (1 : R)) * ad j
        - ad j * (∑ k, (ω k : ℂ) • number a ad k + (∑ k, (ω k : ℂ) / 2) • (1 : R))
      = ∑ k, (ω k : ℂ) • (number a ad k * ad j - ad j * number a ad k) := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  simp only [number_commutator_raise a ad hcomm hadd, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **Lowering a mode removes its energy.** `H a - a H = -ω a`. -/
theorem energy_commutator_lower [Algebra ℂ R] [Fintype M] [DecidableEq M] (ω : M → ℝ)
    (a ad : M → R)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (haa : ∀ k l, a k * a l = a l * a k) (j : M) :
    modeEnergy ω a ad * a j - a j * modeEnergy ω a ad = (-(ω j : ℂ)) • a j := by
  rw [modeEnergy_eq]
  have e : (∑ k, (ω k : ℂ) • number a ad k + (∑ k, (ω k : ℂ) / 2) • (1 : R)) * a j
        - a j * (∑ k, (ω k : ℂ) • number a ad k + (∑ k, (ω k : ℂ) / 2) • (1 : R))
      = ∑ k, (ω k : ℂ) • (number a ad k * a j - a j * number a ad k) := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  simp only [number_commutator_lower a ad hcomm haa, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_neg, neg_smul]

end Quanta

/-! ### States -/

section States

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M : Type*}

/-- **The energy ladder.** If a state has energy `E`, then adding a quantum of mode `j` gives
the eigenvalue equation with `E + ω j`, and removing one gives it with `E - ω j`.
Either resulting vector may be zero. -/
theorem energy_ladder [Fintype M] [DecidableEq M] (ω : M → ℝ) (a ad : M → Module.End ℂ V)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (haa : ∀ k l, a k * a l = a l * a k) (hadd : ∀ k l, ad k * ad l = ad l * ad k)
    (v : V) (E : ℂ) (hv : modeEnergy ω a ad v = E • v) (j : M) :
    modeEnergy ω a ad (ad j v) = (E + ω j) • ad j v
      ∧ modeEnergy ω a ad (a j v) = (E - ω j) • a j v := by
  constructor
  · have h := congrArg (fun T : Module.End ℂ V => T v) (energy_commutator_raise ω a ad hcomm hadd j)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv,
      map_smul] at h
    rw [add_smul, ← h]
    abel
  · have h := congrArg (fun T : Module.End ℂ V => T v) (energy_commutator_lower ω a ad hcomm haa j)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv,
      map_smul] at h
    rw [sub_smul, sub_eq_add_neg, ← neg_smul, ← h]
    abel

/-- The state with one quantum in each mode of the list `ks`, made from the empty state `Ω`. -/
def quanta (ad : M → Module.End ℂ V) (Ω : V) (ks : List M) : V := (ks.map ad).prod Ω

/-- Making one more quantum. -/
theorem quanta_cons (ad : M → Module.End ℂ V) (Ω : V) (k : M) (ks : List M) :
    quanta ad Ω (k :: ks) = ad k (quanta ad Ω ks) := by
  simp [quanta, mul_apply_eq_comp]

/-- **The empty state has the sum of the zero-point energies.** Positivity and uniqueness
of the ground state on polynomials are proved separately. -/
theorem vacuum_energy [Fintype M] (ω : M → ℝ) (a ad : M → Module.End ℂ V) (Ω : V)
    (hΩ : ∀ k, a k Ω = 0) :
    modeEnergy ω a ad Ω = (∑ k, (ω k : ℂ) / 2) • Ω := by
  rw [modeEnergy_eq]
  simp [number, mul_apply_eq_comp, hΩ, LinearMap.add_apply, LinearMap.sum_apply]

/-- **Energies add.** A state with quanta in the modes `ks` has the energy of the empty
state plus `ω k` for each quantum. Each quantum carries its own energy, as a particle does. -/
theorem quanta_energy [Fintype M] [DecidableEq M] (ω : M → ℝ) (a ad : M → Module.End ℂ V)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (haa : ∀ k l, a k * a l = a l * a k) (hadd : ∀ k l, ad k * ad l = ad l * ad k)
    (Ω : V) (hΩ : ∀ k, a k Ω = 0) (ks : List M) :
    modeEnergy ω a ad (quanta ad Ω ks)
      = ((∑ k, (ω k : ℂ) / 2) + ((ks.map ω).sum : ℝ)) • quanta ad Ω ks := by
  induction ks with
  | nil =>
    have h : quanta ad Ω [] = Ω := by simp [quanta]
    rw [h, vacuum_energy ω a ad Ω hΩ]
    simp
  | cons k ks ih =>
    rw [quanta_cons, (energy_ladder ω a ad hcomm haa hadd _ _ ih k).1]
    congr 1
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

/-- **The quanta are bosons.** The state does not depend on the order in which the quanta
were made: two lists that differ by a rearrangement give the same state. So the quanta of one
mode cannot be told apart, and swapping two of them changes nothing.

This restates the hypothesis `hadd` that two creation operators commute, extended from one
swap to any rearrangement. That hypothesis is assumed beside the rule `a a† - a† a = 1`. -/
theorem quanta_are_bosons (ad : M → Module.End ℂ V) (hadd : ∀ k l, ad k * ad l = ad l * ad k)
    (Ω : V) {ks ks' : List M} (h : ks.Perm ks') : quanta ad Ω ks = quanta ad Ω ks' := by
  induction h with
  | nil => rfl
  | cons k _ ih => rw [quanta_cons, quanta_cons, ih]
  | swap k l ks =>
    have h := congrArg (fun T : Module.End ℂ V => T (quanta ad Ω ks)) (hadd l k)
    simp only [mul_apply_eq_comp] at h
    rw [quanta_cons, quanta_cons, quanta_cons, quanta_cons, h]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- **The number operator reads the count.** Applied to a state made of the quanta `ks`,
the operator `a† a` of mode `j` gives back the state times the number of times `j` occurs in
`ks`. So each mode holds a whole number of quanta. -/
theorem number_reads_count [DecidableEq M] (a ad : M → Module.End ℂ V)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (hadd : ∀ k l, ad k * ad l = ad l * ad k) (Ω : V) (hΩ : ∀ k, a k Ω = 0) (j : M)
    (ks : List M) :
    number a ad j (quanta ad Ω ks) = ((ks.count j : ℕ) : ℂ) • quanta ad Ω ks := by
  induction ks with
  | nil =>
    have h : quanta ad Ω [] = Ω := by simp [quanta]
    simp [h, number, mul_apply_eq_comp, hΩ]
  | cons k ks ih =>
    have h := congrArg (fun T : Module.End ℂ V => T (quanta ad Ω ks))
      (number_commutator_raise a ad hcomm hadd j k)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, ih, map_smul] at h
    rw [quanta_cons, eq_add_of_sub_eq h]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, List.count_cons_self]
      push_cast
      rw [add_smul, one_smul]
      exact add_comm _ _
    · rw [ite_eq_right hjk, List.count_cons_of_ne (Ne.symm hjk)]
      simp

end States

/-! ## Quanta that exclude each other

The same construction with a plus sign in place of the minus sign. -/

section Fermi

variable {R : Type*} [Ring R] {M : Type*}

/-- **The exclusion principle.** If raising operators anticommute, raising the same mode
twice gives zero. No mode holds two quanta. This is the hypothesis `hdd` for `k = l`, divided
by two. The rule `c c† + c† c = 1` alone does not give it: `c = c† = σₓ/√2` obeys that rule
and has `c† c† = 1/2` (`anticommutator_alone_allows_double`). -/
theorem exclusion [Algebra ℂ R] (cd : M → R) (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (k : M) :
    cd k * cd k = 0 := by
  have h := hdd k k
  have h2 : (2 : ℂ) • (cd k * cd k) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Swapping two quanta flips the sign.** These quanta are fermions. This restates the
hypothesis `hdd`. -/
theorem fermi_exchange (cd : M → R) (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (k l : M) :
    cd k * cd l = -(cd l * cd k) :=
  eq_neg_of_add_eq_zero_left (hdd k l)

/-- The count of a mode that excludes is its own square. -/
theorem fermi_number_idempotent [Algebra ℂ R] [DecidableEq M] (c cd : M → R)
    (hcd : ∀ k l, c k * cd l + cd l * c k = if k = l then 1 else 0)
    (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (k : M) :
    (cd k * c k) * (cd k * c k) = cd k * c k := by
  have h1 : c k * cd k = 1 - cd k * c k := by
    have h := hcd k k
    rw [ite_eq_left rfl] at h
    exact eq_sub_of_add_eq h
  have h2 := exclusion cd hdd k
  calc (cd k * c k) * (cd k * c k) = cd k * (c k * cd k) * c k := by noncomm_ring
    _ = cd k * c k - (cd k * cd k) * c k * c k := by rw [h1]; noncomm_ring
    _ = cd k * c k := by rw [h2]; noncomm_ring

/-- **A mode that excludes holds zero quanta or one.** Any definite count is `0` or `1`. -/
theorem occupation_zero_or_one [DecidableEq M] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c cd : M → Module.End ℂ V)
    (hcd : ∀ k l, c k * cd l + cd l * c k = if k = l then 1 else 0)
    (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (k : M) (v : V) (hv : v ≠ 0) (n : ℂ)
    (hn : (cd k * c k) v = n • v) : n = 0 ∨ n = 1 := by
  have h := congrArg (fun T : Module.End ℂ V => T v) (fermi_number_idempotent c cd hcd hdd k)
  simp only [mul_apply_eq_comp] at h hn
  rw [hn, map_smul, map_smul, hn, smul_smul] at h
  have h3 : (n * n - n) • v = 0 := by rw [sub_smul, h, sub_self]
  have h4 : n * n - n = 0 := (smul_eq_zero.1 h3).resolve_right hv
  have h5 : n * (n - 1) = 0 := by rw [← h4]; ring
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (sub_eq_zero.1 h6)

/-- The energy of modes that exclude: `Σ ω c† c`. -/
noncomputable def fermiEnergy [Algebra ℂ R] [Fintype M] (ω : M → ℝ) (c cd : M → R) : R :=
  ∑ k, (ω k : ℂ) • (cd k * c k)

/-- **The same energy ladder.** Raising mode `j` adds the energy `ω j`, as for bosons. -/
theorem fermi_energy_ladder [Algebra ℂ R] [Fintype M] [DecidableEq M] (ω : M → ℝ)
    (c cd : M → R)
    (hcd : ∀ k l, c k * cd l + cd l * c k = if k = l then 1 else 0)
    (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (j : M) :
    fermiEnergy ω c cd * cd j - cd j * fermiEnergy ω c cd = (ω j : ℂ) • cd j := by
  have hk : ∀ k, cd k * c k * cd j - cd j * (cd k * c k) = if k = j then cd j else 0 := by
    intro k
    have e : cd k * c k * cd j - cd j * (cd k * c k)
        = cd k * (c k * cd j + cd j * c k) - (cd k * cd j + cd j * cd k) * c k := by
      noncomm_ring
    rw [e, hcd k j, hdd k j, zero_mul, sub_zero]
    split_ifs with h
    · rw [mul_one, h]
    · rw [mul_zero]
  unfold fermiEnergy
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, hk, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Two different modes can both be full.** With an empty state `Ω` that is not zero, the
state with one quantum in each of two different modes is not zero. So exclusion forbids only
two quanta in the same mode. -/
theorem fermi_two_quanta_ne_zero [DecidableEq M] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c cd : M → Module.End ℂ V)
    (hcd : ∀ k l, c k * cd l + cd l * c k = if k = l then 1 else 0)
    (Ω : V) (hΩ : ∀ k, c k Ω = 0) (hΩ0 : Ω ≠ 0) (k l : M) (hkl : k ≠ l) :
    cd k (cd l Ω) ≠ 0 := by
  have ap : ∀ (i j : M) (v : V), c i (cd j v) = (if i = j then v else 0) - cd j (c i v) := by
    intro i j v
    have h := congrArg (fun T : Module.End ℂ V => T v) (hcd i j)
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
    rw [eq_sub_iff_add_eq, h]
    split_ifs <;> simp
  intro h0
  have h1 : c l (c k (cd k (cd l Ω))) = Ω := by
    rw [ap k k, ite_eq_left rfl, ap k l, ite_eq_right hkl, hΩ k, map_zero, sub_zero, map_zero, sub_zero,
      ap l l, ite_eq_left rfl, hΩ l, map_zero, sub_zero]
  rw [h0, map_zero, map_zero] at h1
  exact hΩ0 h1.symm

end Fermi

/-! ## Fock space on polynomials

Polynomials in one variable for each mode realize the bosonic rules. -/

section Fock

variable {M : Type*}

/-- **Fock space.** Polynomials in one variable for each mode. The monomial with exponents
`s` is the state with `s k` quanta in mode `k`. The constant `1` is the empty state. -/
abbrev Fock (M : Type*) := MvPolynomial M ℂ

/-- Raise mode `i`: multiply by the variable of that mode. -/
noncomputable def fockRaise (i : M) : Module.End ℂ (Fock M) :=
  LinearMap.mulLeft ℂ (MvPolynomial.X i)

/-- Lower mode `i`: differentiate in the variable of that mode. -/
noncomputable def fockLower (i : M) : Module.End ℂ (Fock M) :=
  (MvPolynomial.pderiv i).toLinearMap

/-- What raising does. -/
theorem fockRaise_apply (i : M) (f : Fock M) : fockRaise i f = MvPolynomial.X i * f := rfl

/-- What lowering does. -/
theorem fockLower_apply (i : M) (f : Fock M) : fockLower i f = MvPolynomial.pderiv i f := rfl

/-- **The rule of an oscillator holds in Fock space.** `a a† - a† a` is `1` for one mode and
`0` for two different modes. -/
theorem fock_commutator [DecidableEq M] (i j : M) :
    fockLower i * fockRaise j - fockRaise j * fockLower i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  have e : (fockLower i * fockRaise j - fockRaise j * fockLower i) f
      = MvPolynomial.pderiv i (MvPolynomial.X j) * f := by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, fockRaise_apply, fockLower_apply,
      Derivation.leibniz, smul_eq_mul]
    ring
  rw [e]
  by_cases h : i = j
  · subst h
    rw [MvPolynomial.pderiv_X_self, ite_eq_left rfl, one_mul]
    rfl
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), ite_eq_right h, zero_mul]
    rfl

/-- Raising two modes can be done in either order. -/
theorem fockRaise_comm (i j : M) : fockRaise i * fockRaise j = fockRaise j * fockRaise i := by
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, fockRaise_apply]
  ring

/-- Lowering two modes can be done in either order. -/
theorem fockLower_comm (i j : M) : fockLower i * fockLower j = fockLower j * fockLower i := by
  classical
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, fockLower_apply]
  by_cases h : i = j
  · rw [h]
  · ext m
    simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
      Finsupp.single_eq_of_ne (Ne.symm h), add_zero, add_right_comm m]
    ring

/-- The empty state holds no quantum to remove. -/
theorem fockLower_one (i : M) : fockLower i (1 : Fock M) = 0 := by
  rw [fockLower_apply, MvPolynomial.pderiv_one]

/-- In Fock space the state with the quanta `ks` is the product of their variables. -/
theorem fock_quanta (ks : List M) :
    quanta fockRaise (1 : Fock M) ks = (ks.map MvPolynomial.X).prod := by
  induction ks with
  | nil => simp [quanta]
  | cons k ks ih => rw [quanta_cons, ih, fockRaise_apply, List.map_cons, List.prod_cons]

/-- **Every state of quanta exists.** In Fock space no state made by adding quanta to the
empty state is zero. So there is no limit to how many quanta a mode can hold. -/
theorem fock_quanta_ne_zero (ks : List M) : quanta fockRaise (1 : Fock M) ks ≠ 0 := by
  rw [fock_quanta]
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨k, -, hk⟩ := List.mem_map.1 h
  exact MvPolynomial.X_ne_zero k hk

/-- The value of the field in mode `i`, in Fock space: `a + a†`. -/
noncomputable def fockQ (i : M) : Module.End ℂ (Fock M) := fockLower i + fockRaise i

/-- The partner of the field in mode `i`, in Fock space: `(a - a†) / 2i`. -/
noncomputable def fockP (i : M) : Module.End ℂ (Fock M) :=
  (-(I / 2)) • (fockLower i - fockRaise i)

/-- The commutator of two linear combinations reduces to a scalar determinant. -/
theorem fock_linear_commutator [DecidableEq M] (i j : M) (a b c d : ℂ) :
    (a • fockLower i + b • fockRaise i) * (c • fockLower j + d • fockRaise j)
      - (c • fockLower j + d • fockRaise j) * (a • fockLower i + b • fockRaise i)
      = if i = j then (a * d - b * c) • (1 : Module.End ℂ (Fock M)) else 0 := by
  refine (commutator_of_combinations (fockLower i) (fockRaise i) (fockLower j)
    (fockRaise j) a b c d).trans ?_
  rw [fockLower_comm i j, fockRaise_comm i j, sub_self, sub_self,
    fock_commutator, fock_commutator, smul_zero, smul_zero, zero_add, add_zero]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h]
    exact (sub_smul (a * d) (b * c) (1 : Module.End ℂ (Fock M))).symm
  · simp [h, Ne.symm h]

/-- Field values in Fock space commute. -/
theorem fockQ_comm (i j : M) : fockQ i * fockQ j = fockQ j * fockQ i := by
  classical
  simpa [fockQ, sub_eq_zero] using fock_linear_commutator i j 1 1 1 1

theorem fockP_eq (i : M) : fockP i = (-(I / 2)) • fockLower i + (I / 2) • fockRaise i := by
  rw [fockP, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]

/-- Partners in Fock space commute. -/
theorem fockP_comm (i j : M) : fockP i * fockP j = fockP j * fockP i := by
  classical
  simpa [fockP_eq, sub_eq_zero] using
    fock_linear_commutator i j (-(I / 2)) (I / 2) (-(I / 2)) (I / 2)

/-- The value of a field and its partner satisfy the canonical rule. -/
theorem fock_canonical [DecidableEq M] (i j : M) :
    fockQ i * fockP j - fockP j * fockQ i
      = if i = j then I • (1 : Module.End ℂ (Fock M)) else 0 := by
  have h := fock_linear_commutator i j 1 1 (-(I / 2)) (I / 2)
  rw [show 1 * (I / 2) - 1 * -(I / 2) = I by ring] at h
  simpa only [one_smul, fockQ, fockP_eq] using h

/-- **The canonical rule has a model.** For any set of sites there are operators `q` and `p`
that meet the commutation assumptions of `lattice_klein_gordon`. -/
theorem fock_canonical_pairs (X : Type*) [DecidableEq X] :
    ∃ q p : X → Module.End ℂ (Fock X), (∀ x y, q x * q y = q y * q x)
      ∧ (∀ x y, p x * p y = p y * p x)
      ∧ ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : Module.End ℂ (Fock X)) else 0 :=
  ⟨fockQ, fockP, fockQ_comm, fockP_comm, fock_canonical⟩

/-- The energy of the state with `s k` quanta in each mode `k`: `Σ ω (s + 1/2)`. -/
noncomputable def level [Fintype M] (ω : M → ℝ) (s : M →₀ ℕ) : ℝ :=
  ∑ k, ω k * ((s k : ℝ) + 1 / 2)

/-- A level is the lowest level plus `ω` for each quantum. -/
theorem level_eq [Fintype M] (ω : M → ℝ) (s : M →₀ ℕ) :
    level ω s = level ω 0 + ∑ k, ω k * (s k : ℝ) := by
  unfold level
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]
  ring

/-- **Each monomial has a definite energy.** The state with `s k` quanta in mode `k` has
energy `Σ ω (s + 1/2)`. -/
theorem fock_energy_monomial [Fintype M] (ω : M → ℝ) (s : M →₀ ℕ) (c : ℂ) :
    modeEnergy ω fockLower fockRaise (MvPolynomial.monomial s c)
      = ((level ω s : ℝ) : ℂ) • MvPolynomial.monomial s c := by
  unfold modeEnergy level
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    mul_apply_eq_comp, fockRaise_apply, fockLower_apply, MvPolynomial.X_mul_pderiv_monomial,
    one_apply_eq_self]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ (s k)]
  module

/-- The energy acts on each coefficient of a polynomial by the level of its monomial. -/
theorem fock_energy_coeff [Fintype M] (ω : M → ℝ) (f : Fock M) (s : M →₀ ℕ) :
    (modeEnergy ω fockLower fockRaise f).coeff s
      = ((level ω s : ℝ) : ℂ) * f.coeff s := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [fock_energy_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- **The energy levels of the field, exactly.** A number `E` is an energy level of Fock space
if and only if `E = Σ ω (n + 1/2)` for whole numbers `n`, one for each mode. -/
theorem fock_levels [Fintype M] (ω : M → ℝ) (E : ℂ) :
    (∃ f : Fock M, f ≠ 0 ∧ modeEnergy ω fockLower fockRaise f = E • f)
      ↔ ∃ s : M →₀ ℕ, E = ((level ω s : ℝ) : ℂ) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hf
    refine ⟨s, ?_⟩
    have h2 := congrArg (fun q : MvPolynomial _ _ => q.coeff s) h
    rw [fock_energy_coeff, MvPolynomial.coeff_smul, smul_eq_mul] at h2
    exact (mul_right_cancel₀ hs h2).symm
  · rintro ⟨s, rfl⟩
    refine ⟨MvPolynomial.monomial s 1, ?_, fock_energy_monomial ω s 1⟩
    rw [Ne, MvPolynomial.monomial_eq_zero]
    exact one_ne_zero

/-- **No level lies below the empty state.** If every `ω` is positive, the empty state has
the least energy, and no other count of quanta has the same energy. -/
theorem fock_energy_floor [Fintype M] (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (s : M →₀ ℕ) :
    level ω 0 ≤ level ω s ∧ (level ω s = level ω 0 ↔ s = 0) := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ ω k * (s k : ℝ) :=
    fun k _ => mul_nonneg (hω k).le (Nat.cast_nonneg _)
  rw [level_eq ω s]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg hnn), ?_, ?_⟩
  · intro h
    have h0 : ∑ k, ω k * (s k : ℝ) = 0 := by linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
    ext k
    have h3 : (s k : ℝ) = 0 := (mul_eq_zero.1 (h1 k (Finset.mem_univ k))).resolve_left (hω k).ne'
    simpa using h3
  · rintro rfl
    simp

/-- **The empty state is the only state of least energy.** Up to a factor, the constant
polynomial is the only state whose energy is the lowest level. -/
theorem fock_vacuum_unique [Fintype M] (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (f : Fock M)
    (h : modeEnergy ω fockLower fockRaise f = ((level ω 0 : ℝ) : ℂ) • f) :
    f = MvPolynomial.C (f.coeff 0) := by
  classical
  ext s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · rw [← hs]
  · have h2 := congrArg (fun q : MvPolynomial _ _ => q.coeff s) h
    rw [fock_energy_coeff, MvPolynomial.coeff_smul, smul_eq_mul] at h2
    by_contra hne
    have h3 : ((level ω s : ℝ) : ℂ) = ((level ω 0 : ℝ) : ℂ) := mul_right_cancel₀ hne h2
    have h4 : level ω s = level ω 0 := by exact_mod_cast h3
    exact hs ((fock_energy_floor ω hω s).2.1 h4)

/-- **Below any energy there are only finitely many levels.** With every `ω` positive, only
finitely many counts of quanta have energy at most `E`. -/
theorem finitely_many_levels_below [Fintype M] (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (E : ℝ) :
    {s : M →₀ ℕ | level ω s ≤ E}.Finite := by
  classical
  let b : M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => ⌊E / ω k⌋₊
  refine (Set.finite_Iic b).subset fun s hs => ?_
  have hs' : level ω s ≤ E := hs
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ ω k * (s k : ℝ) :=
    fun k _ => mul_nonneg (hω k).le (Nat.cast_nonneg _)
  have h0 : 0 ≤ level ω (0 : M →₀ ℕ) := by
    unfold level
    refine Finset.sum_nonneg fun k _ => ?_
    have := (hω k).le
    positivity
  rw [Set.mem_Iic, Finsupp.le_def]
  intro k
  have h1 : ω k * (s k : ℝ) ≤ ∑ j, ω j * (s j : ℝ) :=
    Finset.single_le_sum hnn (Finset.mem_univ k)
  have h2 : ω k * (s k : ℝ) ≤ E := by
    have := level_eq ω s
    linarith
  have h3 : (s k : ℝ) ≤ E / ω k := by
    rw [le_div_iff₀ (hω k)]
    linarith
  exact Nat.le_floor h3

/-- Swap two modes of bosonic Fock space by renaming the variables. -/
noncomputable def bosonSwap [DecidableEq M] (i j : M) : Module.End ℂ (Fock M) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap i j)).toLinearMap

/-- Swapping two modes twice changes nothing. -/
theorem bosonSwap_involutive [DecidableEq M] (i j : M) :
    bosonSwap i j ∘ₗ bosonSwap i j = LinearMap.id := by
  ext p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, bosonSwap,
    AlgEquiv.toLinearMap_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename]
  have h : Equiv.swap i j ∘ Equiv.swap i j = id := by
    ext k
    exact Equiv.swap_apply_self i j k
  rw [h, MvPolynomial.rename_id_apply]

/-- The swap sends quanta in modes `i`, `j` to quanta in modes `j`, `i`. -/
theorem bosonSwap_two [DecidableEq M] (i j : M) :
    bosonSwap i j (quanta fockRaise (1 : Fock M) [i, j]) =
      quanta fockRaise (1 : Fock M) [j, i] := by
  rw [fock_quanta, fock_quanta]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  unfold bosonSwap
  rw [AlgEquiv.toLinearMap_apply, MvPolynomial.renameEquiv_apply, map_mul,
    MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]

/-- **Bosons exchange with sign `+1`.** Swapping two modes multiplies the two-quantum
state by `+1`. The swap is an involution and the state is not zero, so
`Exchange.exchange_sign` leaves only `+1` and `-1`. `quanta_are_bosons` selects `+1`.
The sign is already fixed by `quanta_are_bosons`, so the exchange box does no work here. The
theorem that uses it to restrict the creation rule is `Links.creation_rule_sign`. -/
theorem boson_exchange_sign [DecidableEq M] (i j : M) :
    bosonSwap i j (quanta fockRaise (1 : Fock M) [i, j]) =
      (1 : ℂ) • quanta fockRaise (1 : Fock M) [i, j] := by
  set ψ := quanta fockRaise (1 : Fock M) [i, j]
  have hP : bosonSwap i j ∘ₗ bosonSwap i j = LinearMap.id := bosonSwap_involutive i j
  have hψ : ψ ≠ 0 := fock_quanta_ne_zero [i, j]
  have htwo : bosonSwap i j ψ = quanta fockRaise (1 : Fock M) [j, i] :=
    bosonSwap_two i j
  have hsame : ψ = quanta fockRaise (1 : Fock M) [j, i] :=
    quanta_are_bosons fockRaise fockRaise_comm (1 : Fock M) (List.Perm.swap j i [])
  have hact : bosonSwap i j ψ = (1 : ℂ) • ψ := by
    rw [htwo, ← hsame]
    exact (one_smul ℂ ψ).symm
  rcases Exchange.exchange_sign (bosonSwap i j) hP ψ hψ 1 hact with _ | h
  · exact hact
  · exact absurd h (by norm_num : (1 : ℂ) ≠ -1)

end Fock

/-! ## The fermionic field on the exterior algebra -/

section Exterior

variable {M : Type*} [DecidableEq M]

/-- The exterior algebra of the single particle modes. For finitely many modes the
coordinate vectors span the entire single particle space. -/
abbrev FermiSpace (M : Type*) := ExteriorAlgebra ℂ (M → ℂ)

/-- Antisymmetric multiplication by the basis vector of mode `i`. -/
noncomputable def fermiRaise (i : M) : Module.End ℂ (FermiSpace M) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single i 1 : M → ℂ))

/-- Contraction with the coordinate of mode `i`. -/
noncomputable def fermiLower (i : M) : Module.End ℂ (FermiSpace M) :=
  CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj i)

/-- Multiplying two exterior generators in opposite orders flips the sign. -/
theorem fermiRaise_anticomm (i j : M) :
    fermiRaise i * fermiRaise j + fermiRaise j * fermiRaise i = 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, fermiRaise, LinearMap.mulLeft_apply,
    ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul, LinearMap.zero_apply]

omit [DecidableEq M] in
/-- Two contractions also anticommute. -/
theorem fermiLower_anticomm (i j : M) :
    fermiLower i * fermiLower j + fermiLower j * fermiLower i = 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, fermiLower, LinearMap.zero_apply]
  exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm _ _ _)

/-- Multiplication and contraction anticommute except in the same mode. -/
theorem fermi_mixed (i j : M) :
    fermiLower i * fermiRaise j + fermiRaise j * fermiLower i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, fermiLower, fermiRaise,
    LinearMap.mulLeft_apply, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul,
    sub_add_cancel, LinearMap.proj_apply, Pi.single_apply]
  split <;> simp

omit [DecidableEq M] in
/-- The scalar unit is the vacuum. -/
theorem fermiLower_one (i : M) : fermiLower i (1 : FermiSpace M) = 0 :=
  CliffordAlgebra.contractLeft_one _ _

/-- All three canonical anticommutation relations hold on one nontrivial space.
The vacuum is nonzero and every lowering operator kills it. -/
theorem fermiModel_rules (M : Type*) [DecidableEq M] :
    (∀ i j : M, fermiLower i * fermiRaise j + fermiRaise j * fermiLower i =
      if i = j then 1 else 0) ∧
    (∀ i j : M, fermiRaise i * fermiRaise j + fermiRaise j * fermiRaise i = 0) ∧
    (∀ i j : M, fermiLower i * fermiLower j + fermiLower j * fermiLower i = 0) ∧
    (1 : FermiSpace M) ≠ 0 ∧ (∀ i : M, fermiLower i (1 : FermiSpace M) = 0) :=
  ⟨fermi_mixed, fermiRaise_anticomm, fermiLower_anticomm, one_ne_zero, fermiLower_one⟩

/-- Swap two modes of the exterior algebra by renaming the basis vectors. -/
noncomputable def fermiSwap (i j : M) : Module.End ℂ (FermiSpace M) :=
  (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (Equiv.swap i j))).toLinearMap

/-- Swapping two modes twice changes nothing. -/
theorem fermiSwap_involutive (i j : M) :
    fermiSwap i j ∘ₗ fermiSwap i j = LinearMap.id := by
  unfold fermiSwap
  rw [← AlgHom.comp_toLinearMap, ExteriorAlgebra.map_comp_map]
  have hcomp : LinearMap.funLeft ℂ ℂ (Equiv.swap i j) ∘ₗ
      LinearMap.funLeft ℂ ℂ (Equiv.swap i j) =
      LinearMap.funLeft ℂ ℂ (id : M → M) := by
    rw [← LinearMap.funLeft_comp]
    congr 1
    ext k
    exact Equiv.swap_apply_self i j k
  rw [hcomp]
  have hid : LinearMap.funLeft ℂ ℂ (id : M → M) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.id_apply]
    exact LinearMap.funLeft_id ℂ ℂ v
  rw [hid, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]

private theorem swap_single (i j : M) :
    LinearMap.funLeft ℂ ℂ (Equiv.swap i j) (Pi.single i (1 : ℂ)) =
      Pi.single j (1 : ℂ) := by
  ext k
  by_cases hij : i = j
  · rw [hij, LinearMap.funLeft_apply, Equiv.swap_self, Equiv.refl_apply]
  · rw [LinearMap.funLeft_apply]
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, Pi.single_eq_of_ne (Ne.symm hij),
        Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · rw [hkj, Equiv.swap_apply_right, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.single_eq_of_ne hki,
          Pi.single_eq_of_ne hkj]

/-- The swap sends one quantum in mode `i` and one in mode `j` to the opposite order. -/
theorem fermiSwap_two (i j : M) :
    fermiSwap i j (fermiRaise i (fermiRaise j (1 : FermiSpace M))) =
      fermiRaise j (fermiRaise i (1 : FermiSpace M)) := by
  unfold fermiSwap fermiRaise
  simp only [LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, map_one,
    ExteriorAlgebra.map_apply_ι]
  have hi := swap_single i j
  have hj := swap_single j i
  rw [Equiv.swap_comm j i] at hj
  rw [hi, hj]

/-- **Fermions exchange with sign `-1`.** Swapping two different modes multiplies the
two-quantum state by `-1`. The swap is an involution and the state is not zero, so
`Exchange.exchange_sign` leaves only `+1` and `-1`. `fermi_exchange` selects `-1`.
The sign is already fixed by `fermi_exchange`, so the exchange box does no work here. The
theorem that uses it to restrict the creation rule is `Links.creation_rule_sign`. -/
theorem fermi_exchange_sign (i j : M) (hij : i ≠ j) :
    fermiSwap i j (fermiRaise i (fermiRaise j (1 : FermiSpace M))) =
      (-1 : ℂ) • fermiRaise i (fermiRaise j (1 : FermiSpace M)) := by
  set ψ := fermiRaise i (fermiRaise j (1 : FermiSpace M))
  have hP : fermiSwap i j ∘ₗ fermiSwap i j = LinearMap.id := fermiSwap_involutive i j
  have hψ : ψ ≠ 0 :=
    fermi_two_quanta_ne_zero fermiLower fermiRaise fermi_mixed (1 : FermiSpace M)
      fermiLower_one one_ne_zero i j hij
  have htwo : fermiSwap i j ψ =
      fermiRaise j (fermiRaise i (1 : FermiSpace M)) := fermiSwap_two i j
  have hex := congrArg (fun T : Module.End ℂ (FermiSpace M) => T (1 : FermiSpace M))
    (fermi_exchange fermiRaise fermiRaise_anticomm j i)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at hex
  have hact : fermiSwap i j ψ = (-1 : ℂ) • ψ := by
    rw [htwo, hex, ← neg_one_smul ℂ ψ]
  rcases Exchange.exchange_sign (fermiSwap i j) hP ψ hψ (-1) hact with h | _
  · exact absurd h (by norm_num : (-1 : ℂ) ≠ 1)
  · exact hact

end Exterior

/-! ## Realizing the lattice field on polynomial states

We start with oscillators on polynomials and build the site operators. Transforming these
back to normal modes recovers multiplication and differentiation exactly. This connects the
spectrum on polynomials to the original nearest-neighbor Hamiltonian.
-/

section Realization

variable {X M R : Type*} [Ring R] [Algebra ℂ R]

/-- Undo the change of coordinates whenever the columns are orthonormal. -/
theorem normal_inverse [Fintype X] [Fintype M] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (v : M → R) (k : M) :
    normal O (normal Oᵀ v) k = v k := by
  have hc : ∀ j, ∑ x, (O x k : ℂ) * (O x j : ℂ) = if k = j then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hO k) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h'
    rw [h']
    split <;> simp
  simp only [normal, Matrix.transpose_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Scaling each value and inversely scaling its partner preserves the canonical rule. -/
theorem scale_canonical [DecidableEq M] (q p : M → R)
    (hqp : ∀ i j, q i * p j - p j * q i = if i = j then I • (1 : R) else 0)
    (u v : M → ℂ) (h : ∀ k, u k * v k = 1) (i j : M) :
    (u i • q i) * (v j • p j) - (v j • p j) * (u i • q i)
      = if i = j then I • (1 : R) else 0 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (v j), ← smul_sub, hqp]
  split
  · subst j
    rw [h, one_smul]
  · rw [smul_zero]

theorem scale_comm (q : M → R) (hq : ∀ i j, q i * q j = q j * q i) (u : M → ℂ) (i j : M) :
    (u i • q i) * (u j • q j) = (u j • q j) * (u i • q i) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (u j), hq]

/-- Recombining the normalized value and momentum recovers the oscillator operators. -/
theorem recover_ladders (u v : R) (α β : ℂ) (h : α * β = 1 / 2) :
    α • β • (u + v) + (I * β) • (2 * α) • (-(I / 2)) • (u - v) = u ∧
    α • β • (u + v) + (-(I * β)) • (2 * α) • (-(I / 2)) • (u - v) = v := by
  have e : I * β * (2 * α) * -(I / 2) = 1 / 2 := by
    linear_combination h - (α * β) * Complex.I_mul_I
  rw [neg_smul (I * β), smul_smul, h, smul_smul, smul_smul, e]
  constructor <;> module

/-- Site value from the oscillators, with normalization 1/√(2ω). -/
noncomputable def siteQ [Fintype M] (O : Matrix X M ℝ) (ω : M → ℝ) :
    X → Module.End ℂ (Fock M) :=
  normal Oᵀ fun k => ((√(2 * ω k) : ℝ) : ℂ)⁻¹ • fockQ k

/-- Site momentum from the oscillators, with normalization -i√(ω/2). -/
noncomputable def siteP [Fintype M] (O : Matrix X M ℝ) (ω : M → ℝ) :
    X → Module.End ℂ (Fock M) :=
  normal Oᵀ fun k => (2 * ((√(ω k / 2) : ℝ) : ℂ)) • fockP k

variable [Fintype M]

theorem siteQ_comm (O : Matrix X M ℝ) (ω : M → ℝ) (x y : X) :
    siteQ O ω x * siteQ O ω y = siteQ O ω y * siteQ O ω x :=
  normal_comm Oᵀ _ (scale_comm fockQ fockQ_comm (fun k => ((√(2 * ω k) : ℝ) : ℂ)⁻¹)) x y

theorem siteP_comm (O : Matrix X M ℝ) (ω : M → ℝ) (x y : X) :
    siteP O ω x * siteP O ω y = siteP O ω y * siteP O ω x :=
  normal_comm Oᵀ _ (scale_comm fockP fockP_comm (fun k => 2 * ((√(ω k / 2) : ℝ) : ℂ))) x y

variable [DecidableEq X] [DecidableEq M]

theorem site_canonical (O : Matrix X M ℝ) (hO' : O * Oᵀ = 1) (ω : M → ℝ)
    (hω : ∀ k, 0 < ω k) (x y : X) :
    siteQ O ω x * siteP O ω y - siteP O ω y * siteQ O ω x =
      if x = y then I • (1 : Module.End ℂ (Fock M)) else 0 := by
  apply normal_commutator Oᵀ (by rw [Matrix.transpose_transpose, hO'])
  apply scale_canonical fockQ fockP fock_canonical
  intro k
  linear_combination 2 * (mode_scalars_complex (ω k) (hω k)).1

variable [Fintype X]

omit [DecidableEq X] in
theorem site_operators_recover (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ)
    (hω : ∀ k, 0 < ω k) (k : M) :
    lower O ω (siteQ O ω) (siteP O ω) k = fockLower k ∧
    raise O ω (siteQ O ω) (siteP O ω) k = fockRaise k := by
  rw [lower_eq, raise_eq, siteQ, siteP, normal_inverse O hO, normal_inverse O hO]
  exact recover_ladders (fockLower k) (fockRaise k) _ _ (mode_scalars_complex (ω k) (hω k)).1

/-- Diagonalization identifies the site Hamiltonian with the energy on polynomials. -/
theorem site_hamiltonian (K : Matrix X X ℝ) (O : Matrix X M ℝ) (hO : Oᵀ * O = 1)
    (hO' : O * Oᵀ = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k)
    (hK : K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ) :
    hamiltonian K (siteQ O ω) (siteP O ω) = modeEnergy ω fockLower fockRaise := by
  rw [hamiltonian_eq_modes K O hO hO' ω hω hK _ _ (site_canonical O hO' ω hω)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [(site_operators_recover O hO ω hω k).1, (site_operators_recover O hO ω hω k).2]

/-- For every positive definite coupling there is an explicit field on polynomials.
It obeys the canonical relations and the lattice Klein-Gordon equation. Its nonzero
eigenvectors have exactly the oscillator levels, including the vacuum shift.

The statement does not tie the frequencies `ω` to `K`; the proof takes them from
`normal_modes_exist`. `lattice_fock_modes` states the tie `K = O diag(ω²) Oᵀ`. -/
theorem lattice_fock_model (K : Matrix X X ℝ) (hK : K.PosDef) :
    ∃ (q p : X → Module.End ℂ (Fock X)) (ω : X → ℝ),
      (∀ k, 0 < ω k) ∧ (∀ x y, q x * q y = q y * q x) ∧
      (∀ x y, p x * p y = p y * p x) ∧
      (∀ x y, q x * p y - p y * q x = if x = y then I • (1 : Module.End ℂ (Fock X)) else 0) ∧
      (∀ x, rate (hamiltonian K q p) (rate (hamiltonian K q p) (q x)) =
        -∑ y, (K x y : ℂ) • q y) ∧
      (∀ E : ℂ, (∃ f : Fock X, f ≠ 0 ∧ hamiltonian K q p f = E • f)
        ↔ ∃ s : X →₀ ℕ, E = ((level ω s : ℝ) : ℂ)) := by
  obtain ⟨O, ω, hO, hO', hω, hk⟩ := normal_modes_exist K hK
  have hqp := site_canonical O hO' ω hω
  refine ⟨siteQ O ω, siteP O ω, ω, hω, siteQ_comm O ω, siteP_comm O ω, hqp, ?_, ?_⟩
  · have hs : ∀ x y, K x y = K y x := by
      intro x y
      simpa using hK.isHermitian.apply y x
    exact lattice_klein_gordon K hs _ _ (siteQ_comm O ω) (siteP_comm O ω) hqp
  · rw [site_hamiltonian K O hO hO' ω hω hk]
    exact fock_levels ω

end Realization

/-! ## Two sites and a periodic lattice -/

/-- The two shapes are uniform motion and equal motion in opposite directions. -/
noncomputable def twoSiteO : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

noncomputable def twoSiteFreq (m : ℝ) : Fin 2 → ℝ := ![m, Real.sqrt (m ^ 2 + 2)]

/-- The frequencies on the two-site spring are exactly m and √(m²+2). -/
theorem two_site_modes (m : ℝ) (hm : 0 < m) :
    twoSiteOᵀ * twoSiteO = 1 ∧ twoSiteO * twoSiteOᵀ = 1 ∧
    (∀ k, 0 < twoSiteFreq m k) ∧
    twoSiteK m = twoSiteO * Matrix.diagonal (fun k => twoSiteFreq m k ^ 2) * twoSiteOᵀ := by
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsym : twoSiteOᵀ = twoSiteO := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hO : twoSiteOᵀ * twoSiteO = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoSiteO, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring_nf <;> simp [hs]
  refine ⟨hO, by rwa [hsym] at hO ⊢, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [twoSiteFreq] <;> positivity
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [twoSiteO, twoSiteFreq, twoSiteK, Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + 2)] <;>
      field_simp <;> rw [hs] <;> ring

/-- Exact energy eigenvalues for two coupled field sites. -/
theorem two_site_spectrum (m : ℝ) (hm : 0 < m) (E : ℂ) :
    (∃ f : Fock (Fin 2), f ≠ 0 ∧
      hamiltonian (twoSiteK m) (siteQ twoSiteO (twoSiteFreq m))
        (siteP twoSiteO (twoSiteFreq m)) f = E • f) ↔
      ∃ s : Fin 2 →₀ ℕ, E =
        ((m * (s 0 + 1 / 2) + Real.sqrt (m ^ 2 + 2) * (s 1 + 1 / 2) : ℝ) : ℂ) := by
  obtain ⟨hO, hO', hω, hK⟩ := two_site_modes m hm
  rw [site_hamiltonian _ _ hO hO' _ hω hK, fock_levels]
  simp only [level, Fin.sum_univ_two, twoSiteFreq, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The forward difference on the ring, at unit spacing. -/
def ringDiff (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ := fun x y =>
  (if y = x + 1 then 1 else 0) - (if y = x then 1 else 0)

/-- The mass term plus the square of a first difference gives the original coupling. -/
theorem ring_factorization (N : ℕ) [NeZero N] (m : ℝ) :
    ringK N m = m ^ 2 • (1 : Matrix (ZMod N) (ZMod N) ℝ) + (ringDiff N)ᵀ * ringDiff N := by
  ext x y
  have hs : ∀ z : ZMod N, x = z + 1 ↔ z = x - 1 := fun z =>
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  simp only [ringK, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, ringDiff, hs, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_add_cancel, eq_comm (a := x)]
  split_ifs <;> ring

/-- A nonzero mass removes the uniform zero-frequency mode on every finite ring. -/
theorem ring_posDef (N : ℕ) [NeZero N] (m : ℝ) (hm : m ≠ 0) : (ringK N m).PosDef := by
  rw [ring_factorization]
  apply (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hm)).add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (ringDiff N)

/-- The algebraic field on the massive ring really has the oscillator levels. The
statement leaves `ω` unnamed; `ring_field_spectrum` gives the frequencies
`√(m² + 4 sin²(πn/N))`. -/
theorem ring_fock_levels (N : ℕ) [NeZero N] (m : ℝ) (hm : m ≠ 0) :
    ∃ (q p : ZMod N → Module.End ℂ (Fock (ZMod N))) (ω : ZMod N → ℝ),
      (∀ k, 0 < ω k) ∧
      (∀ x, rate (hamiltonian (ringK N m) q p) (rate (hamiltonian (ringK N m) q p) (q x))
        = q (x + 1) + q (x - 1) - (2 : ℂ) • q x - ((m : ℂ) ^ 2) • q x) ∧
      (∀ E : ℂ, (∃ f : Fock (ZMod N), f ≠ 0 ∧ hamiltonian (ringK N m) q p f = E • f)
        ↔ ∃ s : ZMod N →₀ ℕ, E = ((level ω s : ℝ) : ℂ)) := by
  obtain ⟨q, p, ω, hω, hqq, hpp, hqp, -, hlevels⟩ :=
    lattice_fock_model _ (ring_posDef N m hm)
  exact ⟨q, p, ω, hω, klein_gordon_on_a_ring N m q p hqq hpp hqp, hlevels⟩

/-! ## The wave carried by a quantum

The wave number k is held fixed as the lattice spacing a approaches zero. The following
derivatives are ordinary derivatives of complex-valued functions of a real variable.
-/

section Waves

open Filter Topology

/-- A phase of unit modulus. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (θ * I)

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  rw [phase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem phase_ne_zero (θ : ℝ) : phase θ ≠ 0 := Complex.exp_ne_zero _

theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- The second derivative along a real coordinate. -/
noncomputable def second (f : ℝ → ℂ) : ℝ → ℂ := deriv (deriv f)

theorem phase_derivative {f : ℝ → ℝ} {u x : ℝ} (h : HasDerivAt f u x) :
    HasDerivAt (fun y => phase (f y)) ((u : ℂ) * I * phase (f x)) x := by
  exact (h.ofReal_comp.mul_const I).cexp.congr_deriv (mul_comm _ _)

theorem phase_second {f : ℝ → ℝ} {u : ℝ} (h : ∀ x, HasDerivAt f u x) (x : ℝ) :
    second (fun y => phase (f y)) x = -((u : ℂ) ^ 2) * phase (f x) := by
  have h' : deriv (fun y => phase (f y)) = fun y => (u : ℂ) * I * phase (f y) :=
    funext fun y => (phase_derivative (h y)).deriv
  rw [second, h', ((phase_derivative (h x)).const_mul ((u : ℂ) * I)).deriv]
  linear_combination ((u : ℂ) ^ 2 * phase (f x)) * Complex.I_mul_I

/-- A plane wave with wave number k and angular frequency ω. -/
noncomputable def wave (k ω t x : ℝ) : ℂ := phase (k * x - ω * t)

theorem wave_ne_zero (k ω t x : ℝ) : wave k ω t x ≠ 0 := phase_ne_zero _

theorem norm_wave (k ω t x : ℝ) : ‖wave k ω t x‖ = 1 := norm_phase _

theorem wave_time (k ω t x : ℝ) :
    HasDerivAt (fun u => wave k ω u x) (-((ω : ℂ) * I) * wave k ω t x) t := by
  have h := phase_derivative (((hasDerivAt_id' t).const_mul ω).const_sub (k * x))
  unfold wave
  simpa using h

theorem wave_space (k ω t x : ℝ) :
    HasDerivAt (wave k ω t) ((k : ℂ) * I * wave k ω t x) x := by
  have h := phase_derivative (((hasDerivAt_id' x).const_mul k).sub_const (ω * t))
  unfold wave
  simpa using h

theorem wave_time_second (k ω t x : ℝ) :
    second (fun u => wave k ω u x) t = -((ω : ℂ) ^ 2) * wave k ω t x := by
  have h := phase_second (fun u => ((hasDerivAt_id' u).const_mul ω).const_sub (k * x)) t
  unfold wave
  simpa using h

theorem wave_space_second (k ω t x : ℝ) :
    second (wave k ω t) x = -((k : ℂ) ^ 2) * wave k ω t x := by
  have h := phase_second (fun y => ((hasDerivAt_id' y).const_mul k).sub_const (ω * t)) x
  unfold wave
  simpa using h

/-- Second central difference divided by the square of the spacing. -/
noncomputable def latticeLaplacian (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (f (x + a) + f (x - a) - 2 * f x) / (a : ℂ) ^ 2

/-- The effective wave number in the quadratic dispersion relation. -/
noncomputable def latticeMomentum (k a : ℝ) : ℝ :=
  2 / a * Real.sin (k * a / 2)

theorem phase_difference (u : ℝ) :
    phase u + phase (-u) - 2 = -4 * (Real.sin (u / 2) : ℂ) ^ 2 := by
  have h : 2 * Real.cos u - 2 = -4 * Real.sin (u / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  rw [phase, phase, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
    Real.sin_neg]
  push_cast at h' ⊢
  linear_combination h'

/-- An exact eigenfunction of the difference operator for any nonzero spacing. -/
theorem lattice_laplacian_plane_wave (a k ω t x : ℝ) (ha : a ≠ 0) :
    latticeLaplacian a (wave k ω t) x =
      -((latticeMomentum k a : ℂ) ^ 2) * wave k ω t x := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hplus : wave k ω t (x + a) = wave k ω t x * phase (k * a) := by
    unfold wave
    rw [← phase_add]
    congr 1
    ring
  have hminus : wave k ω t (x - a) = wave k ω t x * phase (-(k * a)) := by
    unfold wave
    rw [← phase_add]
    congr 1
    ring
  rw [latticeLaplacian, hplus, hminus, mul_comm (2 : ℂ), ← mul_add, ← mul_sub, phase_difference]
  unfold latticeMomentum
  push_cast
  field_simp
  ring

theorem dispersion_iff (m k ω : ℝ) {z : ℂ} (hz : z ≠ 0) :
    -((ω : ℂ) ^ 2) * z = -((k : ℂ) ^ 2) * z - (m : ℂ) ^ 2 * z ↔
      ω ^ 2 = m ^ 2 + k ^ 2 := by
  rw [← sub_mul, mul_left_inj' hz, ← neg_add', neg_inj, add_comm]
  norm_cast

/-- The discrete Klein-Gordon equation picks out exactly the lattice dispersion law. -/
theorem lattice_dispersion (a m k ω t x : ℝ) (ha : a ≠ 0) :
    second (fun u => wave k ω u x) t =
        latticeLaplacian a (wave k ω t) x - (m : ℂ) ^ 2 * wave k ω t x ↔
      ω ^ 2 = m ^ 2 + latticeMomentum k a ^ 2 := by
  rw [wave_time_second, lattice_laplacian_plane_wave _ _ _ _ _ ha]
  exact dispersion_iff _ _ _ (wave_ne_zero _ _ _ _)

/-- The continuous Klein-Gordon equation has precisely the relativistic mass shell. -/
theorem klein_gordon_plane_wave (m k ω t x : ℝ) :
    second (fun u => wave k ω u x) t =
        second (wave k ω t) x - (m : ℂ) ^ 2 * wave k ω t x ↔
      ω ^ 2 = m ^ 2 + k ^ 2 := by
  rw [wave_time_second, wave_space_second]
  exact dispersion_iff _ _ _ (wave_ne_zero _ _ _ _)

/-- The energy and momentum of a uniformly moving particle give such a wave. -/
theorem moving_body_solves_klein_gordon (m v γ t x : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    second (fun u => wave (γ * m * v) (γ * m) u x) t =
      second (wave (γ * m * v) (γ * m) t) x - (m : ℂ) ^ 2 * wave (γ * m * v) (γ * m) t x := by
  rw [klein_gordon_plane_wave, add_comm]
  simpa using Relativity.energy_momentum m v 1 γ one_ne_zero (by simpa using hγ)

/-- The corresponding wave in three spatial dimensions. -/
noncomputable def shellWave (p : Fin 4 → ℝ) (t x y z : ℝ) : ℂ :=
  phase (p 1 * x + p 2 * y + p 3 * z - p 0 * t)

/-- The Klein-Gordon equation in three spatial dimensions, evaluated at one event. -/
def KleinGordon (m : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (t x y z : ℝ) : Prop :=
  second (fun u => ψ u x y z) t =
    second (fun u => ψ t u y z) x + second (fun u => ψ t x u z) y +
      second (ψ t x y) z - (m : ℂ) ^ 2 * ψ t x y z

/-- Both signs of energy solve the equation exactly when the four-momentum is on shell. -/
theorem shell_wave_solves_klein_gordon (m : ℝ) (p : Fin 4 → ℝ) (t x y z : ℝ) :
    KleinGordon m (shellWave p) t x y z ↔ Wigner.interval p = -m ^ 2 := by
  unfold KleinGordon shellWave
  have ht := phase_second (fun u => ((hasDerivAt_id' u).const_mul (p 0)).const_sub
    (p 1 * x + p 2 * y + p 3 * z)) t
  have hx := phase_second (fun u => ((((hasDerivAt_id' u).const_mul (p 1)).add_const
    (p 2 * y)).add_const (p 3 * z)).sub_const (p 0 * t)) x
  have hy := phase_second (fun u => ((((hasDerivAt_id' u).const_mul (p 2)).const_add
    (p 1 * x)).add_const (p 3 * z)).sub_const (p 0 * t)) y
  have hz := phase_second (fun u => (((hasDerivAt_id' u).const_mul (p 3)).const_add
    (p 1 * x + p 2 * y)).sub_const (p 0 * t)) z
  rw [ht, hx, hy, hz, ← add_mul, ← add_mul, ← sub_mul, mul_left_inj' (phase_ne_zero _)]
  simp only [mul_one, Complex.ofReal_neg, neg_sq]
  norm_cast
  unfold Wigner.interval
  constructor <;> intro h <;> linarith

/-- Every momentum in the positive-energy family built in Wigner.lean gives a solution. -/
theorem mass_shell_wave {m : ℝ} (p : Wigner.Shell m) (t x y z : ℝ) :
    KleinGordon m (shellWave p.momentum) t x y z :=
  (shell_wave_solves_klein_gordon _ _ _ _ _ _).mpr p.on_shell

/-! ## Removing the spacing -/

theorem lattice_momentum_sinc (k a : ℝ) (ha : a ≠ 0) :
    latticeMomentum k a = k * Real.sinc (k * a / 2) := by
  by_cases hk : k = 0
  · simp [hk, latticeMomentum]
  rw [latticeMomentum, Real.sinc_of_ne_zero (by positivity)]
  field_simp

/-- For any fixed wave number the discrete momentum tends to k. -/
theorem continuum_momentum (k : ℝ) :
    Tendsto (latticeMomentum k) (𝓝[≠] 0) (𝓝 k) := by
  have hc : Continuous (fun a : ℝ => k * Real.sinc (k * a / 2)) := by fun_prop
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ) (hc.tendsto 0)
  simp only [mul_zero, zero_div, Real.sinc_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (lattice_momentum_sinc k a ha).symm

/-- In the fine-grid limit the mass shell becomes ω² = m² + k². -/
theorem continuum_limit (m k : ℝ) :
    Tendsto (fun a => m ^ 2 + latticeMomentum k a ^ 2)
      (𝓝[≠] 0) (𝓝 (m ^ 2 + k ^ 2)) :=
  tendsto_const_nhds.add ((continuum_momentum k).pow 2)

theorem continuum_frequency (m k : ℝ) :
    Tendsto (fun a => Real.sqrt (m ^ 2 + latticeMomentum k a ^ 2))
      (𝓝[≠] 0) (𝓝 (Real.sqrt (m ^ 2 + k ^ 2))) :=
  (continuum_limit m k).sqrt

theorem lattice_laplacian_limit (k ω t x : ℝ) :
    Tendsto (fun a => latticeLaplacian a (wave k ω t) x)
      (𝓝[≠] 0) (𝓝 (second (wave k ω t) x)) := by
  rw [wave_space_second]
  have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (continuum_momentum k)).pow 2).neg.mul_const (wave k ω t x)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (lattice_laplacian_plane_wave a k ω t x ha).symm

/-- The squared sine error has a global quartic bound. -/
theorem sine_squared_error (u : ℝ) :
    0 ≤ u ^ 2 - Real.sin u ^ 2 ∧ u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 3 := by
  refine ⟨sub_nonneg.mpr Real.sin_sq_le_sq, ?_⟩
  have ha : |u + Real.sin u| ≤ 2 * |u| := by
    linarith [abs_add_le u (Real.sin u), Real.abs_sin_le_abs (x := u)]
  calc u ^ 2 - Real.sin u ^ 2 = (u - Real.sin u) * (u + Real.sin u) := by ring
    _ ≤ |(u - Real.sin u) * (u + Real.sin u)| := le_abs_self _
    _ = |u - Real.sin u| * |u + Real.sin u| := abs_mul _ _
    _ ≤ (|u| ^ 3 / 6) * (2 * |u|) :=
        mul_le_mul (Real.abs_sub_sin_le u) ha (abs_nonneg _) (by positivity)
    _ = |u| ^ 4 / 3 := by ring
    _ = u ^ 4 / 3 := by rw [Even.pow_abs (by decide : Even 4)]

/-- Explicit error for squared frequencies. The lattice always underestimates ω². -/
theorem continuum_error (m k a : ℝ) (ha : a ≠ 0) :
    0 ≤ (m ^ 2 + k ^ 2) - (m ^ 2 + latticeMomentum k a ^ 2) ∧
    (m ^ 2 + k ^ 2) - (m ^ 2 + latticeMomentum k a ^ 2) ≤ k ^ 4 * a ^ 2 / 12 := by
  obtain ⟨hl, hu⟩ := sine_squared_error (k * a / 2)
  have e : (m ^ 2 + k ^ 2) - (m ^ 2 + latticeMomentum k a ^ 2) =
      4 / a ^ 2 * ((k * a / 2) ^ 2 - Real.sin (k * a / 2) ^ 2) := by
    unfold latticeMomentum
    field_simp
    ring
  rw [e]
  refine ⟨mul_nonneg (by positivity) hl, ?_⟩
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 / a ^ 2)).trans_eq
    (by field_simp; ring)

/-! ## Low momentum and the free Schrödinger equation -/

/-- Remove the oscillation of the rest energy. -/
noncomputable def kinetic (m k : ℝ) : ℝ := Real.sqrt (m ^ 2 + k ^ 2) - m

theorem remove_rest_phase (m k t x : ℝ) :
    phase (m * t) * wave k (Real.sqrt (m ^ 2 + k ^ 2)) t x = wave k (kinetic m k) t x := by
  unfold wave kinetic
  rw [← phase_add]
  congr 1
  ring

/-- The exact relativistic correction to the quadratic kinetic energy. -/
theorem kinetic_correction (m k : ℝ) (hm : 0 < m) :
    k ^ 2 / (2 * m) - kinetic m k = kinetic m k ^ 2 / (2 * m) := by
  unfold kinetic
  field_simp
  linear_combination -Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + k ^ 2)

/-- A global error estimate, with no discarded Taylor terms. -/
theorem slow_limit (m k : ℝ) (hm : 0 < m) :
    0 ≤ m + k ^ 2 / (2 * m) - Real.sqrt (m ^ 2 + k ^ 2) ∧
    m + k ^ 2 / (2 * m) - Real.sqrt (m ^ 2 + k ^ 2) ≤ k ^ 4 / (8 * m ^ 3) := by
  have hk : 0 ≤ kinetic m k := by
    refine sub_nonneg.mpr ?_
    exact (Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hc := kinetic_correction m k hm
  have h0 : 0 ≤ kinetic m k ^ 2 / (2 * m) := by positivity
  have he : kinetic m k ≤ k ^ 2 / (2 * m) := sub_nonneg.mp (h0.trans_eq hc.symm)
  rw [show m + k ^ 2 / (2 * m) - Real.sqrt (m ^ 2 + k ^ 2) =
      k ^ 2 / (2 * m) - kinetic m k by unfold kinetic; ring, hc]
  refine ⟨h0, ?_⟩
  calc kinetic m k ^ 2 / (2 * m) ≤ (k ^ 2 / (2 * m)) ^ 2 / (2 * m) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hk he 2) (by positivity)
    _ = _ := by ring

/-- Ratio of the kinetic energy to k² as the momentum tends to zero. -/
theorem kinetic_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun k => kinetic m k / k ^ 2) (𝓝[≠] 0) (𝓝 (1 / (2 * m))) := by
  have hc : ContinuousAt (fun k : ℝ => 1 / (Real.sqrt (m ^ 2 + k ^ 2) + m)) 0 := by
    fun_prop (disch := positivity)
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ) hc.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq hm.le, ← two_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : k ≠ 0 := hk
  unfold kinetic
  field_simp
  linear_combination -Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + k ^ 2)

/-- The differential operator i∂ₜ + ∂ₓ²/(2m), whose kernel is the free equation. -/
noncomputable def schrodingerResidual (m : ℝ) (ψ : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  I * deriv (fun u => ψ u x) t + second (ψ t) x / (2 * (m : ℂ))

theorem wave_residual (m k ω t x : ℝ) :
    schrodingerResidual m (wave k ω) t x =
      ((ω - k ^ 2 / (2 * m) : ℝ) : ℂ) * wave k ω t x := by
  rw [schrodingerResidual, (wave_time k ω t x).deriv, wave_space_second]
  push_cast
  linear_combination (-((ω : ℂ) * wave k ω t x)) * Complex.I_mul_I

/-- A plane wave solves the free equation exactly at the quadratic dispersion. -/
theorem schrodinger_plane_wave (m k ω t x : ℝ) :
    I * deriv (fun u => wave k ω u x) t = -second (wave k ω t) x / (2 * (m : ℂ))
      ↔ ω = k ^ 2 / (2 * m) := by
  rw [neg_div, ← add_eq_zero_iff_eq_neg]
  change schrodingerResidual m (wave k ω) t x = 0 ↔ _
  rw [wave_residual, mul_eq_zero, or_iff_left (wave_ne_zero _ _ _ _),
    Complex.ofReal_eq_zero, sub_eq_zero]

/-- After removing rest energy, the residual of the *actual* relativistic wave is
bounded uniformly in place and time by k⁴/(8m³). -/
theorem slow_quantum_obeys_schrodinger (m k t x : ℝ) (hm : 0 < m) :
    ‖schrodingerResidual m
      (fun u y => phase (m * u) * wave k (Real.sqrt (m ^ 2 + k ^ 2)) u y) t x‖
      ≤ k ^ 4 / (8 * m ^ 3) := by
  have hψ : (fun u y => phase (m * u) * wave k (Real.sqrt (m ^ 2 + k ^ 2)) u y)
      = wave k (kinetic m k) := funext fun u => funext fun y => remove_rest_phase m k u y
  rw [hψ, wave_residual, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hl, hu⟩ := slow_limit m k hm
  rw [abs_of_nonpos (by unfold kinetic; linarith)]
  unfold kinetic
  linarith

/-- The Schrödinger residual is linear over a constant factor. -/
theorem schrodingerResidual_const_mul (m : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) (t x : ℝ) :
    schrodingerResidual m (fun u y => c * ψ u y) t x =
      c * schrodingerResidual m ψ t x := by
  unfold schrodingerResidual
  rw [deriv_const_mul_field c]
  have hsec : second (fun y => c * ψ t y) x = c * second (ψ t) x := by
    rw [second, deriv_const_mul_field' c, deriv_const_mul_field c, second]
  rw [hsec, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The Schrödinger residual of a finite sum is the sum of the residuals. -/
theorem schrodingerResidual_sum {ι : Type*} (m : ℝ) (ψ : ι → ℝ → ℝ → ℂ)
    (s : Finset ι) (t x : ℝ)
    (ht : ∀ i ∈ s, DifferentiableAt ℝ (fun u => ψ i u x) t)
    (hy : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (ψ i t) y)
    (hs : ∀ i ∈ s, DifferentiableAt ℝ (deriv (ψ i t)) x) :
    schrodingerResidual m (fun u y => ∑ i ∈ s, ψ i u y) t x =
      ∑ i ∈ s, schrodingerResidual m (ψ i) t x := by
  have htime :
      deriv (fun u => ∑ i ∈ s, ψ i u x) t =
        ∑ i ∈ s, deriv (fun u => ψ i u x) t :=
    deriv_fun_sum ht
  have hderiv :
      deriv (fun y => ∑ i ∈ s, ψ i t y) =
        fun y => ∑ i ∈ s, deriv (ψ i t) y := by
    funext y
    exact deriv_fun_sum (fun i hi => hy i hi y)
  have hspace :
      second (fun y => ∑ i ∈ s, ψ i t y) x =
        ∑ i ∈ s, second (ψ i t) x := by
    rw [second, hderiv, deriv_fun_sum hs]
    simp only [second]
  rw [schrodingerResidual, htime, hspace, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [schrodingerResidual, div_eq_mul_inv]

/-- A finite sum of slow waves obeys Schrödinger's equation up to the sum of the errors. -/
theorem slow_packet_obeys_schrodinger {ι : Type*} (m : ℝ) (c : ι → ℂ) (k : ι → ℝ)
    (s : Finset ι) (t x : ℝ) (hm : 0 < m) :
    ‖schrodingerResidual m (fun u y => ∑ i ∈ s, c i * phase (m * u) *
        wave (k i) (Real.sqrt (m ^ 2 + (k i) ^ 2)) u y) t x‖ ≤
      ∑ i ∈ s, ‖c i‖ * ((k i) ^ 4 / (8 * m ^ 3)) := by
  have hform :
      (fun u y => ∑ i ∈ s, c i * phase (m * u) *
          wave (k i) (Real.sqrt (m ^ 2 + (k i) ^ 2)) u y) =
        fun u y => ∑ i ∈ s, c i * wave (k i) (kinetic m (k i)) u y := by
    funext u y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, remove_rest_phase]
  let ψ : ι → ℝ → ℝ → ℂ := fun i u y =>
    c i * wave (k i) (kinetic m (k i)) u y
  have ht : ∀ i ∈ s, DifferentiableAt ℝ (fun u => ψ i u x) t := by
    intro i _
    exact ((wave_time (k i) (kinetic m (k i)) t x).const_mul
      (c i)).differentiableAt
  have hy : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (ψ i t) y := by
    intro i _ y
    exact ((wave_space (k i) (kinetic m (k i)) t y).const_mul
      (c i)).differentiableAt
  have hs : ∀ i ∈ s, DifferentiableAt ℝ (deriv (ψ i t)) x := by
    intro i _
    have hd :
        deriv (ψ i t) = fun y => (c i * ((k i : ℂ) * I)) *
          wave (k i) (kinetic m (k i)) t y := by
      funext y
      rw [deriv_const_mul_field (c i),
        (wave_space (k i) (kinetic m (k i)) t y).deriv]
      ring
    rw [hd]
    exact ((wave_space (k i) (kinetic m (k i)) t x).differentiableAt).const_mul _
  rw [hform, schrodingerResidual_sum m ψ s t x ht hy hs]
  refine (norm_sum_le s _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [schrodingerResidual_const_mul m (c i) (wave (k i) (kinetic m (k i))) t x,
    norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hψ : (fun u y => phase (m * u) *
        wave (k i) (Real.sqrt (m ^ 2 + (k i) ^ 2)) u y) =
      wave (k i) (kinetic m (k i)) := by
    funext u y
    exact remove_rest_phase m (k i) u y
  rw [← hψ]
  exact slow_quantum_obeys_schrodinger m (k i) t x hm

end Waves

/-! ## The levels of the field with fixed sources

`sourced_hamiltonian` is an identity between operators. It does not by itself say what the
energy levels are. In the polynomial model of `lattice_fock_model` the sourced energy has no
eigenvector at all when `J ≠ 0`: its raising part takes the top degree of a polynomial up by
one. That degree argument is not formalized here. The field that the sources hold displaced
is a different set of operators on the same space: `q x + (G J) x`, which obeys the same
canonical rules. On it the sourced energy has exactly the free levels, each moved by
`sourceEnergy G J`, and that number is never positive.
-/

section SourcedLevels

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The energy of fixed sources is never positive.** If the coupling `K` is positive
definite and `G` is its inverse, then `sourceEnergy G J = -½ Jᵀ G J` is at most `0`, and it
is `0` only when there are no sources. -/
theorem sourceEnergy_nonpos (K G : Matrix X X ℝ) (hK : K.PosDef) (hG : K * G = 1)
    (J : X → ℝ) : sourceEnergy G J ≤ 0 ∧ (sourceEnergy G J = 0 ↔ J = 0) := by
  have hGi : K⁻¹ = G := Matrix.inv_eq_right_inv hG
  have hGpd : G.PosDef := hGi ▸ hK.inv
  have hpos : ∀ v : X → ℝ, v ≠ 0 → 0 < v ⬝ᵥ G *ᵥ v := fun v hv => by
    simpa using hGpd.dotProduct_mulVec_pos hv
  unfold sourceEnergy
  by_cases hJ : J = 0
  · subst hJ
    simp
  · have := hpos J hJ
    refine ⟨by linarith, ?_⟩
    simp only [hJ, iff_false]
    linarith

/-- The site field of the polynomial model, displaced by the number `c x` at each site. -/
noncomputable def displacedQ {M : Type*} [Fintype M] (O : Matrix X M ℝ) (ω : M → ℝ)
    (c : X → ℝ) : X → Module.End ℂ (Fock M) :=
  shifted (siteQ O ω) (fun x => -c x)

omit [Fintype X] [DecidableEq X] in
theorem displacedQ_comm {M : Type*} [Fintype M] (O : Matrix X M ℝ) (ω : M → ℝ) (c : X → ℝ)
    (x y : X) : displacedQ O ω c x * displacedQ O ω c y = displacedQ O ω c y * displacedQ O ω c x :=
  shifted_comm _ _ (siteQ_comm O ω) x y

omit [Fintype X] in
theorem displaced_canonical {M : Type*} [Fintype M] [DecidableEq M] (O : Matrix X M ℝ)
    (hO' : O * Oᵀ = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (c : X → ℝ) (x y : X) :
    displacedQ O ω c x * siteP O ω y - siteP O ω y * displacedQ O ω c x =
      if x = y then I • (1 : Module.End ℂ (Fock M)) else 0 :=
  shifted_canonical _ _ _ (site_canonical O hO' ω hω) x y

omit [Fintype X] [DecidableEq X] in
/-- Measured from the displacement `c`, the displaced field is the site field again. -/
theorem shifted_displacedQ {M : Type*} [Fintype M] (O : Matrix X M ℝ) (ω : M → ℝ)
    (c : X → ℝ) : shifted (displacedQ O ω c) c = siteQ O ω := by
  funext x
  simp only [shifted, displacedQ, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
    add_sub_cancel_right]

/-- **The levels with sources, for given normal modes.** Let `K = O diag(ω²) Oᵀ` with `O`
orthogonal and every `ω` positive, and let `G` be the inverse of `K`. On the field displaced
by `G J`, the energy with sources `H - Σ J q` has exactly the levels `Σ ω (n + 1/2)` of the
free field, each moved by the same number `sourceEnergy G J = -½ Jᵀ K⁻¹ J`. -/
theorem sourced_site_levels {M : Type*} [Fintype M] [DecidableEq M] (K : Matrix X X ℝ)
    (hKs : ∀ x y, K x y = K y x) (G : Matrix X X ℝ) (hG : K * G = 1) (J : X → ℝ)
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k)
    (hK : K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ) (E : ℂ) :
    (∃ f : Fock M, f ≠ 0 ∧ (hamiltonian K (displacedQ O ω (G *ᵥ J)) (siteP O ω)
        - ∑ x, (J x : ℂ) • displacedQ O ω (G *ᵥ J) x) f = E • f)
      ↔ ∃ s : M →₀ ℕ, E = ((level ω s + sourceEnergy G J : ℝ) : ℂ) := by
  rw [sourced_hamiltonian K hKs G hG J, shifted_displacedQ,
    site_hamiltonian K O hO hO' ω hω hK]
  have key : ∀ f : Fock M,
      (modeEnergy ω fockLower fockRaise + ((sourceEnergy G J : ℝ) : ℂ) • 1) f = E • f
        ↔ modeEnergy ω fockLower fockRaise f = (E - ((sourceEnergy G J : ℝ) : ℂ)) • f := by
    intro f
    rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul,
      eq_sub_iff_add_eq]
  simp only [key]
  rw [fock_levels]
  refine exists_congr fun s => ?_
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- **Fixed sources lower every level by the same amount.** For every positive definite
coupling `K` with inverse `G` there are normal modes `K = O diag(ω²) Oᵀ`, and on polynomials:

* the free field `siteQ`, `siteP` has exactly the levels `Σ ω (n + 1/2)`;
* the field displaced by `G J` obeys the same canonical rules, and with the sources `J`
  its energy has exactly the levels `Σ ω (n + 1/2) + sourceEnergy G J`;
* `sourceEnergy G J = -½ Jᵀ K⁻¹ J` is at most `0`, and is `0` only without sources.

The displaced field is the one the sources hold in place. Without the displacement the sourced
energy has no eigenvector on polynomials, by the degree argument of the section header, which
is not formalized. -/
theorem sourced_fock_levels (K : Matrix X X ℝ) (hK : K.PosDef) (G : Matrix X X ℝ)
    (hG : K * G = 1) (J : X → ℝ) :
    ∃ (O : Matrix X X ℝ) (ω : X → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 < ω k) ∧
      K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ ∧
      (∀ E : ℂ, (∃ f : Fock X, f ≠ 0 ∧ hamiltonian K (siteQ O ω) (siteP O ω) f = E • f)
        ↔ ∃ s : X →₀ ℕ, E = ((level ω s : ℝ) : ℂ)) ∧
      (∀ x y, displacedQ O ω (G *ᵥ J) x * displacedQ O ω (G *ᵥ J) y
        = displacedQ O ω (G *ᵥ J) y * displacedQ O ω (G *ᵥ J) x) ∧
      (∀ x y, displacedQ O ω (G *ᵥ J) x * siteP O ω y - siteP O ω y * displacedQ O ω (G *ᵥ J) x
        = if x = y then I • (1 : Module.End ℂ (Fock X)) else 0) ∧
      (∀ E : ℂ, (∃ f : Fock X, f ≠ 0 ∧ (hamiltonian K (displacedQ O ω (G *ᵥ J)) (siteP O ω)
          - ∑ x, (J x : ℂ) • displacedQ O ω (G *ᵥ J) x) f = E • f)
        ↔ ∃ s : X →₀ ℕ, E = ((level ω s + sourceEnergy G J : ℝ) : ℂ)) ∧
      sourceEnergy G J ≤ 0 ∧ (sourceEnergy G J = 0 ↔ J = 0) := by
  obtain ⟨O, ω, hO, hO', hω, hk⟩ := normal_modes_exist K hK
  have hKs : ∀ x y, K x y = K y x := fun x y => by simpa using hK.isHermitian.apply y x
  refine ⟨O, ω, hO, hO', hω, hk, ?_, displacedQ_comm O ω _,
    displaced_canonical O hO' ω hω _, sourced_site_levels K hKs G hG J O hO hO' ω hω hk,
    sourceEnergy_nonpos K G hK hG J⟩
  intro E
  rw [site_hamiltonian K O hO hO' ω hω hk]
  exact fock_levels ω E

end SourcedLevels

/-! ## The frequencies of the field on a ring

The coupling `ringK N m` multiplies the plane wave `x ↦ e^{2πi n x / N}` by
`m² + 4 sin²(πn/N)`. The plane waves form a basis, so these numbers, counted with
multiplicity, are the squares of the normal-mode frequencies. They obey the lattice
dispersion law of `lattice_dispersion` with wave number `2πn/N` and spacing `1`.
-/

section RingFrequencies

/-- A real symmetric matrix written as `O diag(d) Oᵀ` with `Oᵀ O = 1` has the
characteristic polynomial `∏ (X - d k)`. -/
theorem charpoly_of_modes {X : Type*} [Fintype X] [DecidableEq X] (K O : Matrix X X ℝ)
    (hO : Oᵀ * O = 1) (d : X → ℝ) (hK : K = O * Matrix.diagonal d * Oᵀ) :
    K.charpoly = ∏ k, (Polynomial.X - Polynomial.C (d k)) := by
  rw [hK, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- The roots of `∏ (X - g i)`, with multiplicity, are the values `g i`. -/
theorem roots_prod_univ {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (g i))).roots = Finset.univ.val.map g := by
  have h : (Finset.univ.val.map g).map (fun a => Polynomial.X - Polynomial.C a)
      = Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C (g i)) := Multiset.map_map _ _ _
  rw [Finset.prod_eq_multiset_prod, ← h, Polynomial.roots_multiset_prod_X_sub_C]

/-- Two functions on finite types with the same values, counted with multiplicity, differ
by a relabeling. -/
theorem exists_equiv_of_map_eq {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq γ]
    (f : ι → γ) (g : κ → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : ι ≃ κ, ∀ i, g (σ i) = f i := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using h1
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

/-- Relabeling the modes relabels the levels. -/
theorem level_equiv {M M' : Type*} [Fintype M] [Fintype M'] (g : M' → ℝ) (σ : M ≃ M')
    (s : M →₀ ℕ) : level (fun k => g (σ k)) s = level g (Finsupp.equivMapDomain σ s) := by
  unfold level
  rw [← Equiv.sum_comp σ (fun n => g n * (((Finsupp.equivMapDomain σ s) n : ℝ) + 1 / 2))]
  simp [Finsupp.equivMapDomain_apply]

variable (N : ℕ) [NeZero N] (m : ℝ)

/-- The squared frequency of the wave with wave number `2πn/N` on a ring of `N` sites at unit
spacing: `m² + 4 sin²(πn/N)`. -/
noncomputable def ringFreqSq (n : ZMod N) : ℝ :=
  m ^ 2 + 4 * Real.sin (Real.pi * n.val / N) ^ 2

/-- The frequency of the wave `n` on the ring: `√(m² + 4 sin²(πn/N))`. -/
noncomputable def ringFreq (n : ZMod N) : ℝ := √(ringFreqSq N m n)

omit [NeZero N] in
/-- **The ring frequencies obey the lattice dispersion law.** At spacing `1` and wave number
`2πn/N`, `ringFreqSq` is `m² + latticeMomentum²`, the law that `lattice_dispersion` finds for
plane waves. -/
theorem ringFreqSq_eq_dispersion (n : ZMod N) :
    ringFreqSq N m n = m ^ 2 + latticeMomentum (2 * Real.pi * n.val / N) 1 ^ 2 := by
  unfold ringFreqSq latticeMomentum
  have h : 2 * Real.pi * n.val / N * 1 / 2 = Real.pi * n.val / N := by ring
  rw [h]
  ring

/-- The plane waves on the ring, as the columns of a matrix: `x ↦ e^{2πi x n / N}`. -/
noncomputable def ringWaves : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun x n => ZMod.stdAddChar (x * n)

/-- The inverse of `ringWaves`. -/
noncomputable def ringWavesInv : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun n y => (N : ℂ)⁻¹ * ZMod.stdAddChar (-(n * y))

theorem ringWaves_mul_inv : ringWaves N * ringWavesInv N = 1 := by
  ext x y
  simp only [ringWaves, ringWavesInv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have h : ∀ n : ZMod N, ZMod.stdAddChar (x * n) * ((N : ℂ)⁻¹ * ZMod.stdAddChar (-(n * y)))
      = (N : ℂ)⁻¹ * ZMod.stdAddChar (n * (x - y)) := by
    intro n
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  by_cases hxy : x = y
  · simp [hxy, hN]
  · simp [hxy, sub_eq_zero]

/-- The number by which the coupling of the ring multiplies the plane wave `n`. -/
noncomputable def ringEigen (n : ZMod N) : ℂ :=
  (m : ℂ) ^ 2 + 2 - ZMod.stdAddChar n - ZMod.stdAddChar (-n)

/-- **Plane waves are the normal modes of the ring.** -/
theorem ringK_waves :
    (ringK N m).map Complex.ofRealHom * ringWaves N
      = ringWaves N * Matrix.diagonal (ringEigen N m) := by
  ext x n
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.map_apply, ringK, ringWaves, Matrix.of_apply,
    Complex.ofRealHom_eq_coe]
  have h : ∀ y : ZMod N, ((((if y = x then m ^ 2 + 2 else 0) - (if y = x + 1 then 1 else 0)
      - (if y = x - 1 then 1 else 0) : ℝ)) : ℂ) * ZMod.stdAddChar (y * n)
      = (if y = x then ((m : ℂ) ^ 2 + 2) * ZMod.stdAddChar (y * n) else 0)
        - (if y = x + 1 then ZMod.stdAddChar (y * n) else 0)
        - (if y = x - 1 then ZMod.stdAddChar (y * n) else 0) := by
    intro y
    split_ifs <;> push_cast <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : ZMod.stdAddChar ((x + 1) * n) = ZMod.stdAddChar (x * n) * ZMod.stdAddChar n := by
    rw [add_mul, one_mul, AddChar.map_add_eq_mul]
  have e2 : ZMod.stdAddChar ((x - 1) * n)
      = ZMod.stdAddChar (x * n) * ZMod.stdAddChar (-n) := by
    rw [sub_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [e1, e2]
  unfold ringEigen
  ring

/-- The eigenvalue of the plane wave `n` is the real number `m² + 4 sin²(πn/N)`. -/
theorem ringEigen_eq (n : ZMod N) : ringEigen N m n = (ringFreqSq N m n : ℂ) := by
  set θ : ℝ := 2 * Real.pi * n.val / N
  have h1 : ZMod.stdAddChar n = Complex.exp (θ * I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [θ]
    push_cast
    ring
  have h2 : ZMod.stdAddChar (-n) = Complex.exp ((-θ : ℝ) * I) := by
    rw [AddChar.map_neg_eq_inv, h1, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hc : ZMod.stdAddChar n + ZMod.stdAddChar (-n) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have hθ : θ = 2 * (Real.pi * n.val / N) := by simp only [θ]; ring
  have hr : 2 - 2 * Real.cos θ = 4 * Real.sin (Real.pi * n.val / N) ^ 2 := by
    rw [hθ, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (Real.pi * n.val / N)
    linear_combination -4 * this
  unfold ringEigen ringFreqSq
  have hc' : (m : ℂ) ^ 2 + 2 - ZMod.stdAddChar n - ZMod.stdAddChar (-n)
      = (m : ℂ) ^ 2 + 2 - (ZMod.stdAddChar n + ZMod.stdAddChar (-n)) := by ring
  rw [hc', hc, ← hr]
  push_cast
  ring

/-- The characteristic polynomial of the ring coupling is `∏ (X - (m² + 4 sin²(πn/N)))`. -/
theorem ring_charpoly :
    ((ringK N m).map Complex.ofRealHom).charpoly
      = ∏ n, (Polynomial.X - Polynomial.C ((ringFreqSq N m n : ℝ) : ℂ)) := by
  have hFG := ringWaves_mul_inv N
  have hGF : ringWavesInv N * ringWaves N = 1 := mul_eq_one_comm.1 hFG
  have h : (ringK N m).map Complex.ofRealHom
      = ringWaves N * Matrix.diagonal (ringEigen N m) * ringWavesInv N := by
    rw [← ringK_waves, Matrix.mul_assoc, hFG, Matrix.mul_one]
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hGF, Matrix.one_mul,
    Matrix.charpoly_diagonal]
  simp only [ringEigen_eq]

/-- **The normal-mode frequencies of the ring.** Whenever `ringK N m = O diag(ω²) Oᵀ` with
`O` orthogonal, the numbers `ω k²`, counted with multiplicity, are the numbers
`m² + 4 sin²(πn/N)` for `n = 0, ..., N - 1`. -/
theorem ring_mode_frequencies (O : Matrix (ZMod N) (ZMod N) ℝ) (ω : ZMod N → ℝ)
    (hO : Oᵀ * O = 1) (hK : ringK N m = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ) :
    Finset.univ.val.map (fun k => ω k ^ 2) = Finset.univ.val.map (ringFreqSq N m) := by
  have h2 := ring_charpoly N m
  rw [Matrix.charpoly_map, charpoly_of_modes _ O hO _ hK, Polynomial.map_prod] at h2
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe] at h2
  have h3 := congrArg Polynomial.roots h2
  rw [roots_prod_univ, roots_prod_univ] at h3
  apply Multiset.map_injective Complex.ofReal_injective
  rw [Multiset.map_map, Multiset.map_map]
  exact h3

/-- **The quantum field on a ring, with its frequencies.** On a ring of `N` sites with mass
`m ≠ 0` there are site operators on polynomials that obey the canonical rules and the
Klein-Gordon equation of the ring, and whose energy has exactly the levels
`Σₙ ωₙ (sₙ + 1/2)` for whole numbers `sₙ`, where `ωₙ = √(m² + 4 sin²(πn/N))` is the frequency
of the wave with wave number `2πn/N` (`ringFreqSq_eq_dispersion`). So the quanta have the
energies of the plane waves of the lattice dispersion law, with wave number `2πn/N` read as the
momentum. Only the energies are proved: no momentum operator appears, and the normal modes are
matched to the labels `n` through a relabeling of the list of frequencies. -/
theorem ring_field_spectrum (hm : m ≠ 0) :
    ∃ q p : ZMod N → Module.End ℂ (Fock (ZMod N)),
      (∀ x y, q x * q y = q y * q x) ∧ (∀ x y, p x * p y = p y * p x) ∧
      (∀ x y, q x * p y - p y * q x
        = if x = y then I • (1 : Module.End ℂ (Fock (ZMod N))) else 0) ∧
      (∀ x, rate (hamiltonian (ringK N m) q p) (rate (hamiltonian (ringK N m) q p) (q x))
        = q (x + 1) + q (x - 1) - (2 : ℂ) • q x - ((m : ℂ) ^ 2) • q x) ∧
      ∀ E : ℂ, (∃ f : Fock (ZMod N), f ≠ 0 ∧ hamiltonian (ringK N m) q p f = E • f)
        ↔ ∃ s : ZMod N →₀ ℕ, E = ((level (ringFreq N m) s : ℝ) : ℂ) := by
  obtain ⟨O, ω, hO, hO', hω, hK⟩ := normal_modes_exist _ (ring_posDef N m hm)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_eq _ _ (ring_mode_frequencies N m O ω hO hK)
  have hωσ : ω = fun k => ringFreq N m (σ k) := by
    funext k
    unfold ringFreq
    rw [hσ k, Real.sqrt_sq (hω k).le]
  have hqp := site_canonical O hO' ω hω
  refine ⟨siteQ O ω, siteP O ω, siteQ_comm O ω, siteP_comm O ω, hqp,
    klein_gordon_on_a_ring N m _ _ (siteQ_comm O ω) (siteP_comm O ω) hqp, fun E => ?_⟩
  rw [site_hamiltonian _ O hO hO' ω hω hK, fock_levels]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Finsupp.equivMapDomain σ s, ?_⟩
    rw [hωσ, level_equiv]
  · rintro ⟨s, rfl⟩
    refine ⟨Finsupp.equivMapDomain σ.symm s, ?_⟩
    rw [hωσ, level_equiv]
    congr 3
    ext n
    simp [Finsupp.equivMapDomain_apply]

end RingFrequencies

/-! ## The normal modes in the lattice model -/

/-- **`lattice_fock_model` with its frequencies named.** For a positive definite coupling `K`,
the frequencies `ω` of the polynomial model are those of the normal modes: `K = O diag(ω²) Oᵀ`
with `O` orthogonal. So `ω k²` are the eigenvalues of `K`, and the levels of the site
Hamiltonian are exactly `Σ ω (n + 1/2)`. -/
theorem lattice_fock_modes {X : Type*} [Fintype X] [DecidableEq X] (K : Matrix X X ℝ)
    (hK : K.PosDef) :
    ∃ (O : Matrix X X ℝ) (ω : X → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 < ω k) ∧
      K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ ∧
      ∀ E : ℂ, (∃ f : Fock X, f ≠ 0 ∧ hamiltonian K (siteQ O ω) (siteP O ω) f = E • f)
        ↔ ∃ s : X →₀ ℕ, E = ((level ω s : ℝ) : ℂ) := by
  obtain ⟨O, ω, hO, hO', hω, hk⟩ := normal_modes_exist K hK
  refine ⟨O, ω, hO, hO', hω, hk, fun E => ?_⟩
  rw [site_hamiltonian K O hO hO' ω hω hk]
  exact fock_levels ω E

/-! ## The force between two sources on a ring

On the two-site lattice of `like_sources_attract` there is only one distance, so a falling
energy cannot be seen there. On a ring of `N` sites the inverse of the coupling is known in
closed form. With `cosh μ = 1 + m²/2`, the static field at distance `d` from a unit source is
`cosh (μ (d - N/2)) / (2 sinh μ sinh (μ N / 2))`. It is positive and it falls as `d` grows up to
half way around the ring. So the energy shared by two like sources rises as they move apart:
the force between them is an attraction.
-/

section RingGreen

variable (N : ℕ) [NeZero N] (m : ℝ)

/-- The rate at which the static field of a source falls off on the ring: `cosh μ = 1 + m²/2`. -/
noncomputable def ringMu : ℝ := Real.arcosh (1 + m ^ 2 / 2)

theorem cosh_ringMu : 2 * Real.cosh (ringMu m) = m ^ 2 + 2 := by
  unfold ringMu
  rw [Real.cosh_arcosh (le_add_of_nonneg_right (by positivity))]
  ring

theorem ringMu_pos (hm : m ≠ 0) : 0 < ringMu m :=
  Real.arcosh_pos (by have := sq_pos_of_ne_zero hm; linarith)

/-- The static field at distance `t` around the ring, before it is normalized. -/
noncomputable def ringProfile (t : ℝ) : ℝ := Real.cosh (ringMu m * (t - N / 2))

/-- **The inverse of the ring coupling.** Entry `(x, y)` is the static field at `y` of a unit
source at `x`. `ringK_mul_ringG` checks that it is the inverse. -/
noncomputable def ringG : Matrix (ZMod N) (ZMod N) ℝ := fun x y =>
  ringProfile N m (y - x).val / (2 * Real.sinh (ringMu m) * Real.sinh (ringMu m * N / 2))

omit [NeZero N] in
theorem ringProfile_step (t : ℝ) :
    ringProfile N m (t + 1) + ringProfile N m (t - 1) = (m ^ 2 + 2) * ringProfile N m t := by
  unfold ringProfile
  rw [← cosh_ringMu m]
  have h1 : ringMu m * (t + 1 - N / 2) = ringMu m * (t - N / 2) + ringMu m := by ring
  have h2 : ringMu m * (t - 1 - N / 2) = ringMu m * (t - N / 2) - ringMu m := by ring
  rw [h1, h2, Real.cosh_add, Real.cosh_sub]
  ring

omit [NeZero N] in
theorem ringProfile_zero :
    (m ^ 2 + 2) * ringProfile N m 0 - 2 * ringProfile N m 1
      = 2 * Real.sinh (ringMu m) * Real.sinh (ringMu m * N / 2) := by
  unfold ringProfile
  rw [← cosh_ringMu m]
  have h1 : ringMu m * (0 - N / 2) = -(ringMu m * N / 2) := by ring
  have h2 : ringMu m * (1 - N / 2) = -(ringMu m * N / 2 - ringMu m) := by ring
  rw [h1, h2, Real.cosh_neg, Real.cosh_neg, Real.cosh_sub]
  ring

omit [NeZero N] in
theorem ringProfile_reflect (t : ℝ) : ringProfile N m (N - t) = ringProfile N m t := by
  unfold ringProfile
  rw [← Real.cosh_neg]
  congr 1
  ring

/-- The profile is periodic: at any whole-number position `j ≤ N` it agrees with the profile
at `j` read as a site of the ring. -/
theorem ringProfile_of_cast (w : ZMod N) (j : ℕ) (hj : j ≤ N) (hw : (j : ZMod N) = w) :
    ringProfile N m w.val = ringProfile N m j := by
  rcases lt_or_eq_of_le hj with h | h
  · rw [← hw, ZMod.val_cast_of_lt h]
  · subst h
    rw [← hw, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero]
    have := ringProfile_reflect j m 0
    rw [sub_zero] at this
    exact this.symm

theorem ringG_denom_pos (hm : m ≠ 0) :
    0 < 2 * Real.sinh (ringMu m) * Real.sinh (ringMu m * N / 2) := by
  have hμ := ringMu_pos m hm
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : 0 < Real.sinh (ringMu m) := Real.sinh_pos_iff.2 hμ
  have h2 : 0 < Real.sinh (ringMu m * N / 2) := Real.sinh_pos_iff.2 (by positivity)
  exact mul_pos (mul_pos two_pos h1) h2

/-- **`ringG` is the inverse of the ring coupling.** -/
theorem ringK_mul_ringG (hm : m ≠ 0) : ringK N m * ringG N m = 1 := by
  have hD := (ringG_denom_pos N m hm).ne'
  ext x y
  have hsum : (ringK N m * ringG N m) x y = (m ^ 2 + 2) * ringG N m x y
      - ringG N m (x + 1) y - ringG N m (x - 1) y := by
    simp only [Matrix.mul_apply, ringK, sub_mul, ite_mul, zero_mul, one_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, Matrix.one_apply]
  simp only [ringG]
  have e1 : y - (x + 1) = (y - x) - 1 := by ring
  have e2 : y - (x - 1) = (y - x) + 1 := by ring
  have hxy : x = y ↔ y - x = 0 := by rw [sub_eq_zero, eq_comm]
  rw [e1, e2]
  generalize y - x = w at hxy ⊢
  have hv : w.val < N := ZMod.val_lt w
  have hwv : ((w.val : ℕ) : ZMod N) = w := ZMod.natCast_zmod_val w
  have hplus : ringProfile N m (w + 1).val = ringProfile N m (w.val + 1 : ℕ) :=
    ringProfile_of_cast N m _ (w.val + 1) hv (by push_cast; rw [hwv])
  rw [hplus]
  have hdiv : ∀ A B C : ℝ, (m ^ 2 + 2) * (A / (2 * Real.sinh (ringMu m)
      * Real.sinh (ringMu m * N / 2))) - B / (2 * Real.sinh (ringMu m)
      * Real.sinh (ringMu m * N / 2)) - C / (2 * Real.sinh (ringMu m)
      * Real.sinh (ringMu m * N / 2))
      = ((m ^ 2 + 2) * A - B - C) / (2 * Real.sinh (ringMu m)
        * Real.sinh (ringMu m * N / 2)) := fun A B C => by ring
  rw [hdiv]
  by_cases h0 : w.val = 0
  · have hw0 : w = 0 := (ZMod.val_eq_zero w).1 h0
    have hminus : ringProfile N m (w - 1).val = ringProfile N m (N - 1 : ℕ) :=
      ringProfile_of_cast N m _ (N - 1) (Nat.sub_le N 1)
        (by rw [hw0, Nat.cast_sub NeZero.one_le, ZMod.natCast_self]; simp)
    rw [hminus, ite_eq_left (hxy.2 hw0), h0, Nat.cast_sub NeZero.one_le, ringProfile_reflect]
    push_cast
    have hz := ringProfile_zero N m
    rw [show (m ^ 2 + 2) * ringProfile N m 0 - ringProfile N m 1 - ringProfile N m 1
      = 2 * Real.sinh (ringMu m) * Real.sinh (ringMu m * N / 2) by linarith]
    exact div_self hD
  · have hw0 : w ≠ 0 := fun h => h0 ((ZMod.val_eq_zero w).2 h)
    have h1 : 1 ≤ w.val := Nat.one_le_iff_ne_zero.2 h0
    have hminus : ringProfile N m (w - 1).val = ringProfile N m (w.val - 1 : ℕ) :=
      ringProfile_of_cast N m _ (w.val - 1) (by omega)
        (by rw [Nat.cast_sub h1, hwv]; simp)
    rw [hminus, ite_eq_right (fun h => hw0 (hxy.1 h)), Nat.cast_sub h1]
    push_cast
    have := ringProfile_step N m (w.val : ℝ)
    rw [show (m ^ 2 + 2) * ringProfile N m (w.val : ℝ) - ringProfile N m ((w.val : ℝ) - 1)
      - ringProfile N m ((w.val : ℝ) + 1) = 0 by linarith, zero_div]

/-- The static field of a point source is positive everywhere on the ring. -/
theorem ringG_pos (hm : m ≠ 0) (x y : ZMod N) : 0 < ringG N m x y :=
  div_pos (Real.cosh_pos _) (ringG_denom_pos N m hm)

/-- **The static field falls with distance, up to half way around the ring.** -/
theorem ringG_falls (hm : m ≠ 0) (r r' : ℕ) (hr : r < r') (hr' : 2 * r' ≤ N) :
    ringG N m 0 (r' : ZMod N) < ringG N m 0 (r : ZMod N) := by
  have hμ := ringMu_pos m hm
  have hrN : r < N := by omega
  have hr'N : r' < N := by omega
  unfold ringG
  rw [sub_zero, sub_zero, ZMod.val_cast_of_lt hrN, ZMod.val_cast_of_lt hr'N]
  apply div_lt_div_of_pos_right _ (ringG_denom_pos N m hm)
  unfold ringProfile
  rw [Real.cosh_lt_cosh]
  have h1 : (r : ℝ) < r' := by exact_mod_cast hr
  have h2 : 2 * (r' : ℝ) ≤ N := by exact_mod_cast hr'
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)),
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith))]
  nlinarith

/-- The energy that two sources share: the energy of the pair minus the energies of each
source alone. -/
noncomputable def interaction {X : Type*} [Fintype X] [DecidableEq X] (G : Matrix X X ℝ)
    (x y : X) (g₁ g₂ : ℝ) : ℝ :=
  sourceEnergy G (twoSources x y g₁ g₂) - sourceEnergy G (twoSources x y g₁ 0)
    - sourceEnergy G (twoSources x y 0 g₂)

/-- **Like sources attract on a ring.** Put a source of strength `g₁` at site `0` and one of
strength `g₂` at site `r` of a ring of `N` sites with mass `m ≠ 0`, and let `G` be the inverse
of the coupling (`ringK_mul_ringG`). If the sources are alike (`g₁ g₂ > 0`), the energy they
share is negative, and it rises as the second source moves from `r` to a farther site `r'`, up
to half way around the ring. Moving like sources apart costs energy, so the force between them
pulls them together. -/
theorem ring_like_sources_attract (hm : m ≠ 0) (g₁ g₂ : ℝ) (hg : 0 < g₁ * g₂) (r r' : ℕ)
    (hr : r < r') (hr' : 2 * r' ≤ N) :
    interaction (ringG N m) 0 (r : ZMod N) g₁ g₂ < 0 ∧
      interaction (ringG N m) 0 (r : ZMod N) g₁ g₂
        < interaction (ringG N m) 0 (r' : ZMod N) g₁ g₂ := by
  have hG := ringK_mul_ringG N m hm
  have hI : ∀ s : ZMod N, interaction (ringG N m) 0 s g₁ g₂ = -(g₁ * g₂ * ringG N m 0 s) := by
    intro s
    unfold interaction
    rw [two_source_energy (ringK N m) (ringG N m) (ringK_symm N m) hG]
    ring
  rw [hI, hI]
  have hpos := ringG_pos N m hm 0 (r : ZMod N)
  have hfall := ringG_falls N m hm r r' hr hr'
  constructor
  · nlinarith
  · nlinarith

end RingGreen

/-! ## Exclusion needs its own rule -/

/-- **The rule `c c† + c† c = 1` alone does not exclude.** The matrix `c = σₓ/√2` is its own
adjoint and obeys `c c† + c† c = 1`, yet `c† c† = 1/2` is not zero. So `exclusion` needs its
hypothesis that two creation operators anticommute. -/
theorem anticommutator_alone_allows_double :
    ∃ c : Matrix (Fin 2) (Fin 2) ℂ, c.conjTranspose = c ∧
      c * c.conjTranspose + c.conjTranspose * c = 1 ∧ c.conjTranspose * c.conjTranspose ≠ 0 := by
  set a : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with ha_def
  have ha : a * a = 1 / 2 := by
    rw [ha_def, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs : star a = a := Complex.conj_ofReal _
  have hc : (!![0, a; a, 0] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = !![0, a; a, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hs]
  refine ⟨!![0, a; a, 0], hc, ?_, ?_⟩
  · rw [hc, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [hc, Matrix.mul_fin_two]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [ha] at h00

end Theory.QuantumField
