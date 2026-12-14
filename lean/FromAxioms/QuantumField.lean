import Mathlib
import FromAxioms.Relativity
import FromAxioms.Wigner

/-!
# A free quantum field, built exactly

**Work in progress.** This file is not imported by the project yet and has not been audited.
Of the results listed under "What is proved" below, three groups are in the file so far: the
wave equation on a lattice, the normal modes, and fixed sources. The other groups, and the
models `fock_canonical_pairs` and `two_site_modes`, are not written here yet. See `TODO.md`.

A quantum field is a quantum system with one pair of quantities at every point of space: the
value of the field there, and how fast that value changes. This file builds such a field
exactly, for a space made of finitely many points, and proves what it does.

Units are chosen so that `ħ = 1` and `c = 1`. The rate of change of a quantity `O` is
`dO/dt = i (H O - O H)`, where `H` is the energy. This is the same rule as in `Continuity.lean`,
where a state changes by `U' = -i H U`.

## What is taken as given

* **The canonical rule.** The value `q x` of the field at a site and its partner `p x` obey
  `q x p y - p y q x = i` when `x = y` and `0` otherwise. Values at different sites commute,
  and so do partners. This is how quantum theory treats a pair like position and momentum.
* **The energy.** `H = 1/2 Σ p² + 1/2 Σ K q q`, where the matrix `K` couples each site to its
  neighbors. It is the simplest energy that gives a wave equation.

Neither is empty: `fock_canonical_pairs` builds such a field, and `normal_modes_exist` and
`two_site_modes` supply the modes.

## What is proved

* `rate_position`, `rate_momentum`, `lattice_klein_gordon`, `klein_gordon_on_a_ring`: the
  field obeys the wave equation `q'' = -K q`. On a ring of sites this is the Klein-Gordon
  equation with the second difference in place of the second derivative.
* `mode_commutator`, `hamiltonian_eq_modes`: in the right coordinates the field is a set of
  independent oscillators, one for each wave, and `H = Σ ω (a† a + 1/2)`.
* `energy_ladder`, `quanta_energy`, `quanta_are_bosons`, `number_reads_count`: each oscillator
  holds a whole number of quanta. A quantum of mode `j` adds the energy `ω j`. Energies add.
  The state does not depend on the order in which the quanta are made. So the quanta are
  identical particles, and they are bosons.
* `fock_commutator`, `fock_energy_monomial`, `fock_levels`, `fock_energy_floor`,
  `finitely_many_levels_below`: a model, called Fock space. Its energy levels are exactly
  the sums of whole multiples of the `ω`. No level lies below the empty state. Below any
  given energy there are only finitely many levels.
* `lattice_laplacian_plane_wave`, `lattice_dispersion`, `continuum_limit`,
  `klein_gordon_plane_wave`, `moving_body_solves_klein_gordon`,
  `shell_wave_solves_klein_gordon`: a wave of wave number `k` has `ω² = m² + k²` when the
  sites are close together. That is the relation between the energy and the momentum of a
  particle of mass `m` from `Relativity.lean` and `Wigner.lean`.
* `slow_limit`, `schrodinger_plane_wave`, `slow_quantum_obeys_schrodinger`: for a slow quantum
  `ω` is `m + k²/2m`, up to an error of at most `k⁴/8m³`. So its wave obeys Schrödinger's
  free wave equation up to that error.
* `exclusion`, `occupation_zero_or_one`, `fermi_exchange`, `fermi_energy_ladder`,
  `fermiModel_rules`: the same for modes that anticommute. No mode holds two quanta, and
  swapping two quanta flips the sign. These quanta are fermions.
* `sourced_hamiltonian`, `sourced_hamiltonian_eq_modes`, `two_source_energy`,
  `like_sources_attract`: with fixed sources `J` every energy level moves down by
  `1/2 J K⁻¹ J`. The part that depends on two sources is `-g₁ g₂ (K⁻¹) x y`, which is
  negative for like sources on the smallest lattice. A field of spin 0 makes like sources
  attract.

## What is not proved

Space is a finite set of sites, or the modes are finitely many. The limit of close sites is
taken only for the relation between `ω` and `k`. The only interaction is with fixed sources.
Fields that interact with each other are not built.
-/

namespace FromAxioms.QuantumField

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
    Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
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
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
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
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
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
  simp only [hqp, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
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
    rw [if_pos rfl, if_pos rfl, smul_smul, smul_smul, ← sub_smul]
    generalize ((√(ω k / 2) : ℝ) : ℂ) = α at hαβ ⊢
    generalize ((√(2 * ω k) : ℝ) : ℂ)⁻¹ = β at hαβ ⊢
    have hs : α * -(I * β) * I - I * β * α * I = 1 := by
      linear_combination (2 : ℂ) * hαβ - (2 * α * β) * Complex.I_mul_I
    rw [hs, one_smul]
  · rw [if_neg hkl, if_neg hkl, if_neg (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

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
    rw [if_pos rfl, smul_smul, smul_smul, ← sub_smul]
    have hs : ((√(ω k / 2) : ℝ) : ℂ) * (I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * I
        - I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹ * ((√(ω k / 2) : ℝ) : ℂ) * I = 0 := by ring
    rw [hs, zero_smul]
  · rw [if_neg hkl, if_neg (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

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
    rw [if_pos rfl, smul_smul, smul_smul, ← sub_smul]
    have hs : ((√(ω k / 2) : ℝ) : ℂ) * -(I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * I
        - -(I * ((√(2 * ω k) : ℝ) : ℂ)⁻¹) * ((√(ω k / 2) : ℝ) : ℂ) * I = 0 := by ring
    rw [hs, zero_smul]
  · rw [if_neg hkl, if_neg (Ne.symm hkl), smul_zero, smul_zero, sub_zero]

/-- The energy of one mode, in normal coordinates: `ω (a† a + 1/2) = (ω² Q² + P²) / 2`. -/
theorem raise_mul_lower {X M : Type*} [Fintype X] [DecidableEq X] [DecidableEq M]
    (O : Matrix X M ℝ) (hO : Oᵀ * O = 1) (ω : M → ℝ) (hω : ∀ k, 0 < ω k) (q p : X → R)
    (hqp : ∀ x y, q x * p y - p y * q x = if x = y then I • (1 : R) else 0) (k : M) :
    (ω k : ℂ) • (raise O ω q p k * lower O ω q p k + (1 / 2 : ℂ) • 1)
      = ((ω k : ℂ) ^ 2 / 2) • (normal O q k * normal O q k)
        + (1 / 2 : ℂ) • (normal O p k * normal O p k) := by
  have hc := normal_commutator O hO q p hqp k k
  rw [if_pos rfl] at hc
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
  simp only [hKK, hOO, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_smul,
    Finset.smul_sum]
  rw [add_comm]

/-- **The waves exist.** Every symmetric coupling `K` that costs energy for any displacement
has a full set of waves: an orthogonal `O` and positive `ω` with `K = O diag(ω²) Oᵀ`. This is
the spectral theorem. So the assumptions of `hamiltonian_eq_modes` can always be met. -/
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

/-- **Fixed sources shift the field and lower the energy.** Add the term `-Σ J q` to the
energy: a source of strength `J x` sits at each site and pulls on the field. Let `G` be the
inverse of `K`. Then the new energy is the old energy written for the shifted field
`q - G J`, plus the number `sourceEnergy G J`. Nothing is neglected. -/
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

/-- **With sources, the field is still a set of independent oscillators.** Every energy
level of the field moves by the same amount, `sourceEnergy G J`. -/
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
    Finset.mem_univ, if_true, add_zero, zero_add]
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

/-- **Like sources attract through a field of spin 0.** On the two-site lattice, two sources
of the same sign have less energy together than the sum of what each has alone. So the field
pulls them toward each other. Sources of opposite sign repel. -/
theorem like_sources_attract (m : ℝ) (hm : m ≠ 0) (g₁ g₂ : ℝ) (hg : 0 < g₁ * g₂) :
    sourceEnergy (twoSiteG m) (twoSources 0 1 g₁ g₂)
      < sourceEnergy (twoSiteG m) (twoSources 0 1 g₁ 0)
        + sourceEnergy (twoSiteG m) (twoSources 0 1 0 g₂) := by
  rw [two_source_energy (twoSiteK m) (twoSiteG m) (twoSiteK_symm m) (twoSite_inverse m hm)]
  have h := mul_pos hg (twoSite_green_pos m hm)
  linarith

end Sources

end FromAxioms.QuantumField
