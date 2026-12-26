import Mathlib
import math.Irreducible

/-!
# Step 7: particles are labelled by mass and spin

The page's Step 7 quotes Wigner's 1939 classification: in a world that obeys quantum theory
and special relativity, a particle is labelled by its mass and its spin, spin comes in steps
of one half, and a massless particle has at most two spin states.

The full classification needs the theory of infinite-dimensional representations of the
symmetry group of special relativity, which Mathlib does not have. This file proves the
algebra that the classification rests on.

* Spin one half is the qubit: the Pauli matrices obey the rules of rotations, and
  `s (s + 1) = 3/4` (`spin_comm_xy`, `spin_half_casimir`, and the lemmas before them).
* `little_group_massless`: from the commutation rules of rotations `J` and boosts `K`,
  three of the symmetries that are left over for a particle moving at the top speed are one
  rotation `J3` and two more, `A` and `B`. They obey the rules of the turn and the two
  shifts of a plane. That there are no others is not proved here.
* `lorentz_generators`, `light_ray_fixed`: the commutation rules are not an empty
  assumption. The ordinary 4×4 matrices that rotate and boost `(t, x, y, z)` obey them, and
  `A`, `B`, `J3` are symmetries that leave a light ray alone. Every change of frame that
  keeps the ray is a turn about `z` and a sideways shift, perhaps with a mirror
  (`Helicity.light_ray_little_group`; with determinant one there is no mirror,
  `Helicity.light_ray_little_group_proper`).
* `translations_act_trivially`: with finitely many spin states and symmetries that keep
  probabilities (Hermitian generators), `A` and `B` must be zero. Only `J3` is left, so a
  massless particle carries a single number, its helicity.
* `spin_is_half_integer`, `spin_ladder`: for a particle with mass, where all three rotations
  are left over, the top spin value `s` satisfies `2 s = 0, 1, 2, ...`, and stepping down
  from the top state gives zero after at most `2 s + 1` states. That the `2 s + 1` states
  before that are nonzero and linearly independent, so that the ladder has exactly
  `2 s + 1` rungs, is `Helicity.massive_spin_states`.
* `little_group_massive`: the symmetries that leave a particle at rest alone do not mix time
  with space, and act on space by a rotation or a reflection (the group O(3)).

Conventions. Commutators are written out: `a * b - b * a`. Units have `ħ = 1`.
-/

namespace Theory.Spin

open Complex

noncomputable section

/-! ## Spin one half: the Pauli matrices -/

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Entry-by-entry check of an identity between 2×2 matrices built from the Pauli matrices. -/
local macro "pauli_entries" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
      simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]))

/-- Measuring spin along x twice in a row is the same as doing nothing to the numbers:
`σx` squares to one. -/
theorem σx_sq : σx * σx = 1 := by pauli_entries

/-- `σy` squares to one. -/
theorem σy_sq : σy * σy = 1 := by pauli_entries

/-- `σz` squares to one. -/
theorem σz_sq : σz * σz = 1 := by pauli_entries

/-- The product of two different Pauli matrices is `i` times the third, in cyclic order. -/
theorem σx_mul_σy : σx * σy = I • σz := by pauli_entries

/-- The product of two different Pauli matrices is `i` times the third, in cyclic order. -/
theorem σy_mul_σz : σy * σz = I • σx := by pauli_entries

/-- The product of two different Pauli matrices is `i` times the third, in cyclic order. -/
theorem σz_mul_σx : σz * σx = I • σy := by pauli_entries

/-- Against cyclic order the product picks up a minus sign. -/
theorem σy_mul_σx : σy * σx = -(I • σz) := by pauli_entries

/-- Against cyclic order the product picks up a minus sign. -/
theorem σz_mul_σy : σz * σy = -(I • σx) := by pauli_entries

/-- Against cyclic order the product picks up a minus sign. -/
theorem σx_mul_σz : σx * σz = -(I • σy) := by pauli_entries

/-- Two different Pauli matrices anticommute. -/
theorem σx_anticomm_σy : σx * σy + σy * σx = 0 := by
  rw [σx_mul_σy, σy_mul_σx, add_neg_cancel]

/-- Two different Pauli matrices anticommute. -/
theorem σy_anticomm_σz : σy * σz + σz * σy = 0 := by
  rw [σy_mul_σz, σz_mul_σy, add_neg_cancel]

/-- Two different Pauli matrices anticommute. -/
theorem σz_anticomm_σx : σz * σx + σx * σz = 0 := by
  rw [σz_mul_σx, σx_mul_σz, add_neg_cancel]

/-- Spin along x of a spin-one-half particle. -/
def Sx : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • σx

/-- Spin along y of a spin-one-half particle. -/
def Sy : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • σy

/-- Spin along z of a spin-one-half particle. -/
def Sz : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • σz

/-- The qubit of Part one is a spin. Half the Pauli matrices obey the commutation rule of
rotations about the x, y and z axes. -/
theorem spin_comm_xy : Sx * Sy - Sy * Sx = I • Sz := by
  simp only [Sx, Sy, Sz, Matrix.smul_mul, Matrix.mul_smul, σx_mul_σy, σy_mul_σx]
  module

/-- The rotation rule, second of three. -/
theorem spin_comm_yz : Sy * Sz - Sz * Sy = I • Sx := by
  simp only [Sx, Sy, Sz, Matrix.smul_mul, Matrix.mul_smul, σy_mul_σz, σz_mul_σy]
  module

/-- The rotation rule, third of three. -/
theorem spin_comm_zx : Sz * Sx - Sx * Sz = I • Sy := by
  simp only [Sx, Sy, Sz, Matrix.smul_mul, Matrix.mul_smul, σz_mul_σx, σx_mul_σz]
  module

/-- The total spin of the qubit is one half: `S² = s (s + 1)` with `s = 1/2` gives `3/4`. -/
theorem spin_half_casimir :
    Sx * Sx + Sy * Sy + Sz * Sz = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [Sx, Sy, Sz, Matrix.smul_mul, Matrix.mul_smul, σx_sq, σy_sq, σz_sq]
  module

/-! ## The symmetries of special relativity, and what is left over for a light ray -/

/-- The fifteen commutation rules of the symmetries of special relativity: three rotations
`J1 J2 J3` and three boosts `K1 K2 K3`. Two rotations combine into a rotation, a rotation
turns a boost into another boost, and two boosts combine into a rotation (with a minus sign,
which is where special relativity differs from Galileo's rules). -/
structure IsLorentzAlgebra {R : Type*} [Ring R] [Algebra ℂ R] (J1 J2 J3 K1 K2 K3 : R) : Prop where
  J1_J2 : J1 * J2 - J2 * J1 = I • J3
  J2_J3 : J2 * J3 - J3 * J2 = I • J1
  J3_J1 : J3 * J1 - J1 * J3 = I • J2
  J1_K2 : J1 * K2 - K2 * J1 = I • K3
  J2_K3 : J2 * K3 - K3 * J2 = I • K1
  J3_K1 : J3 * K1 - K1 * J3 = I • K2
  J2_K1 : J2 * K1 - K1 * J2 = -(I • K3)
  J3_K2 : J3 * K2 - K2 * J3 = -(I • K1)
  J1_K3 : J1 * K3 - K3 * J1 = -(I • K2)
  J1_K1 : J1 * K1 - K1 * J1 = 0
  J2_K2 : J2 * K2 - K2 * J2 = 0
  J3_K3 : J3 * K3 - K3 * J3 = 0
  K1_K2 : K1 * K2 - K2 * K1 = -(I • J3)
  K2_K3 : K2 * K3 - K3 * K2 = -(I • J1)
  K3_K1 : K3 * K1 - K1 * K3 = -(I • J2)

/-- What is left over for a massless particle. Take a particle moving along the z axis at
the top speed. Out of rotations `J` and boosts `K`, form `A = J2 + K1` and `B = -J1 + K2`.
Then `A` and `B` commute with each other, and the rotation `J3` turns `A` into `B` and `B`
into minus `A`. These are the rules for two shifts of a plane and a rotation of it.
Only eight of the fifteen commutation rules are needed, and they are the hypotheses here. -/
theorem little_group_massless {R : Type*} [Ring R] [Algebra ℂ R] (J1 J2 J3 K1 K2 : R)
    (hJ12 : J1 * J2 - J2 * J1 = I • J3) (hJ23 : J2 * J3 - J3 * J2 = I • J1)
    (hJ31 : J3 * J1 - J1 * J3 = I • J2)
    (hJ1K1 : J1 * K1 - K1 * J1 = 0) (hJ2K2 : J2 * K2 - K2 * J2 = 0)
    (hJ3K1 : J3 * K1 - K1 * J3 = I • K2) (hJ3K2 : J3 * K2 - K2 * J3 = -(I • K1))
    (hK12 : K1 * K2 - K2 * K1 = -(I • J3)) :
    (J2 + K1) * (-J1 + K2) - (-J1 + K2) * (J2 + K1) = 0 ∧
      J3 * (J2 + K1) - (J2 + K1) * J3 = I • (-J1 + K2) ∧
      J3 * (-J1 + K2) - (-J1 + K2) * J3 = -(I • (J2 + K1)) := by
  have k1 : (J2 + K1) * (-J1 + K2) - (-J1 + K2) * (J2 + K1)
      = (J1 * J2 - J2 * J1) + (J2 * K2 - K2 * J2) + (J1 * K1 - K1 * J1)
        + (K1 * K2 - K2 * K1) := by
    noncomm_ring
  have k2 : J3 * (J2 + K1) - (J2 + K1) * J3
      = -(J2 * J3 - J3 * J2) + (J3 * K1 - K1 * J3) := by
    noncomm_ring
  have k3 : J3 * (-J1 + K2) - (-J1 + K2) * J3
      = -(J3 * J1 - J1 * J3) + (J3 * K2 - K2 * J3) := by
    noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · rw [k1, hJ12, hJ2K2, hJ1K1, hK12]
    module
  · rw [k2, hJ23, hJ3K1]
    module
  · rw [k3, hJ31, hJ3K2]
    module

/-- The same statement, starting from the full list of fifteen commutation rules. -/
theorem IsLorentzAlgebra.little_group {R : Type*} [Ring R] [Algebra ℂ R]
    {J1 J2 J3 K1 K2 K3 : R} (h : IsLorentzAlgebra J1 J2 J3 K1 K2 K3) :
    (J2 + K1) * (-J1 + K2) - (-J1 + K2) * (J2 + K1) = 0 ∧
      J3 * (J2 + K1) - (J2 + K1) * J3 = I • (-J1 + K2) ∧
      J3 * (-J1 + K2) - (-J1 + K2) * J3 = -(I • (J2 + K1)) :=
  little_group_massless J1 J2 J3 K1 K2 h.J1_J2 h.J2_J3 h.J3_J1 h.J1_K1 h.J2_K2 h.J3_K1 h.J3_K2
    h.K1_K2

/-! ## The commutation rules hold for ordinary rotations and boosts

Convention. The matrices act on columns `(t, x, y, z)`, with rows and columns numbered
`0, 1, 2, 3`. Rotations: `(J_i)_{jk} = -i ε_{ijk}` on the three space rows and columns.
Boosts: `K_i` has the entry `-i` in places `(0, i)` and `(i, 0)`. With these signs,
`exp(-i θ J3)` turns the x axis toward the y axis, `exp(-i η K1)` is a boost along x, and all
fifteen commutation rules hold in the form listed in `IsLorentzAlgebra`. -/

namespace Vec

/-- Generator of rotations about the x axis, acting on `(t, x, y, z)`. -/
def J1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -I; 0, 0, I, 0]

/-- Generator of rotations about the y axis, acting on `(t, x, y, z)`. -/
def J2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, I; 0, 0, 0, 0; 0, -I, 0, 0]

/-- Generator of rotations about the z axis, acting on `(t, x, y, z)`. -/
def J3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, -I, 0; 0, I, 0, 0; 0, 0, 0, 0]

/-- Generator of boosts along the x axis, acting on `(t, x, y, z)`. -/
def K1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -I, 0, 0; -I, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Generator of boosts along the y axis, acting on `(t, x, y, z)`. -/
def K2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -I, 0; 0, 0, 0, 0; -I, 0, 0, 0; 0, 0, 0, 0]

/-- Generator of boosts along the z axis, acting on `(t, x, y, z)`. -/
def K3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -I; 0, 0, 0, 0; 0, 0, 0, 0; -I, 0, 0, 0]

/-- A light ray along the z axis: the energy and momentum `(1, 0, 0, 1)` of a massless
particle moving in the z direction. -/
def lightRay : Fin 4 → ℂ := ![1, 0, 0, 1]

end Vec

/-- Entry-by-entry check of an identity between the 4×4 matrices above. -/
local macro "lorentz_entries" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Vec.J1, Vec.J2, Vec.J3, Vec.K1, Vec.K2, Vec.K3, Matrix.mul_apply,
        Fin.sum_univ_four]))

set_option maxHeartbeats 1600000 in
/-- The commutation rules are not an empty assumption. The ordinary rotations and boosts of
`(t, x, y, z)` obey all fifteen of them. -/
theorem lorentz_generators :
    IsLorentzAlgebra Vec.J1 Vec.J2 Vec.J3 Vec.K1 Vec.K2 Vec.K3 where
  J1_J2 := by lorentz_entries
  J2_J3 := by lorentz_entries
  J3_J1 := by lorentz_entries
  J1_K2 := by lorentz_entries
  J2_K3 := by lorentz_entries
  J3_K1 := by lorentz_entries
  J2_K1 := by lorentz_entries
  J3_K2 := by lorentz_entries
  J1_K3 := by lorentz_entries
  J1_K1 := by lorentz_entries
  J2_K2 := by lorentz_entries
  J3_K3 := by lorentz_entries
  K1_K2 := by lorentz_entries
  K2_K3 := by lorentz_entries
  K3_K1 := by lorentz_entries

/-- `A = J2 + K1`, `B = -J1 + K2` and `J3` are symmetries that leave a light ray along z
alone: each of them sends the vector `(1, 0, 0, 1)` to zero. So they are among the left-over
symmetries of a massless particle moving along z. That there are no others is not proved here.
For the changes of frame themselves, `Helicity.light_ray_little_group` shows that every change
of frame that keeps the ray is a turn about z and a sideways shift, perhaps followed by a
mirror. -/
theorem light_ray_fixed :
    (Vec.J2 + Vec.K1).mulVec Vec.lightRay = 0 ∧
      (-Vec.J1 + Vec.K2).mulVec Vec.lightRay = 0 ∧
      Vec.J3.mulVec Vec.lightRay = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [Vec.J1, Vec.J2, Vec.J3, Vec.K1, Vec.K2, Vec.lightRay, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- For the ordinary rotations and boosts, the left-over symmetries of a light ray obey the
rules of two shifts and one rotation of a plane. -/
theorem little_group_of_light_ray :
    (Vec.J2 + Vec.K1) * (-Vec.J1 + Vec.K2) - (-Vec.J1 + Vec.K2) * (Vec.J2 + Vec.K1) = 0 ∧
      Vec.J3 * (Vec.J2 + Vec.K1) - (Vec.J2 + Vec.K1) * Vec.J3 = I • (-Vec.J1 + Vec.K2) ∧
      Vec.J3 * (-Vec.J1 + Vec.K2) - (-Vec.J1 + Vec.K2) * Vec.J3 = -(I • (Vec.J2 + Vec.K1)) :=
  lorentz_generators.little_group

/-! ## A massless particle: only helicity survives -/

section Massless

open scoped ComplexOrder

/-- A massless particle has one number, its helicity. Suppose the particle has finitely many
spin states (the matrices are `n × n`), and its left-over symmetries `J`, `A`, `B` obey the
rules found in `little_group_massless`: `A` and `B` commute, `[J, A] = i B`, `[J, B] = -i A`.
If the symmetries keep probabilities, so that `B` is Hermitian, then `A = 0` and `B = 0`.
Only the rotation `J` about the direction of motion acts, and its value is the helicity.
This theorem is about the generators only. That one state carries one helicity, and that a
mirror pairs helicity `h` with `-h` to give exactly two states, are proved for the group in
`Helicity.character_eq_helicity`, `Helicity.mirror_flips_helicity` and
`Helicity.finrank_eq_two`; the two states need the mirror. -/
theorem translations_act_trivially {n : Type*} [Fintype n] [DecidableEq n] (J A B : Matrix n n ℂ)
    (hB : B.IsHermitian) (hAB : A * B = B * A)
    (hJA : J * A - A * J = Complex.I • B) (hJB : J * B - B * J = -(Complex.I • A)) :
    A = 0 ∧ B = 0 := by
  have h1 : Complex.I • (B * B) = (J * A - A * J) * B := by
    rw [hJA, Matrix.smul_mul]
  have h2 : ((J * A - A * J) * B).trace = 0 := by
    rw [sub_mul, Matrix.trace_sub]
    have e1 : (A * J * B).trace = (J * B * A).trace := by
      rw [Matrix.trace_mul_cycle A J B, Matrix.trace_mul_cycle B A J]
    rw [e1, Matrix.mul_assoc J A B, Matrix.mul_assoc J B A, hAB, sub_self]
  have h3 : (B * B).trace = 0 := by
    have h := congrArg Matrix.trace h1
    rw [Matrix.trace_smul, h2, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hB0 : B = 0 := by
    have h4 : (B.conjTranspose * B).trace = 0 := by
      rw [hB.eq]
      exact h3
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4
  refine ⟨?_, hB0⟩
  rw [hB0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hJB
  have h5 : Complex.I • A = 0 := neg_eq_zero.mp hJB.symm
  exact (smul_eq_zero.mp h5).resolve_left Complex.I_ne_zero

end Massless

/-! ## A particle with mass: spin comes in steps of one half -/

section Massive

/- In Mathlib the commutator bracket `⁅a, b⁆ = a * b - b * a` on a ring is switched on per
file. This line does that. It adds no assumption. -/
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- From the three rotation generators, build the raising operator `Jx + i Jy`, the lowering
operator `Jx - i Jy` and `2 Jz`. They form what Mathlib calls an `sl₂` triple. -/
theorem sl2_of_spin (Jx Jy Jz : Module.End ℂ V)
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz) (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy) (hJz : Jz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Jz) (Jx + Complex.I • Jy) (Jx - Complex.I • Jy) := by
  have hI : (2 * I * I : ℂ) = -2 := by linear_combination (2 : ℂ) * I_mul_I
  have hI' : (-2 * I * I : ℂ) = 2 := by linear_combination (-2 : ℂ) * I_mul_I
  refine ⟨smul_ne_zero two_ne_zero hJz, ?_, ?_, ?_⟩
  · rw [Ring.lie_def]
    have key : (Jx + I • Jy) * (Jx - I • Jy) - (Jx - I • Jy) * (Jx + I • Jy)
        = (-2 * I) • (Jx * Jy - Jy * Jx) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      module
    rw [key, hxy, smul_smul, hI']
  · rw [Ring.lie_def]
    have key : ((2 : ℂ) • Jz) * (Jx + I • Jy) - (Jx + I • Jy) * ((2 : ℂ) • Jz)
        = (2 : ℂ) • (Jz * Jx - Jx * Jz) - (2 * I) • (Jy * Jz - Jz * Jy) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [key, hzx, hyz, smul_smul (2 * I) I Jx, hI]
    module
  · rw [Ring.lie_def]
    have key : ((2 : ℂ) • Jz) * (Jx - I • Jy) - (Jx - I • Jy) * ((2 : ℂ) • Jz)
        = (2 : ℂ) • (Jz * Jx - Jx * Jz) + (2 * I) • (Jy * Jz - Jz * Jy) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      module
    rw [key, hzx, hyz, smul_smul (2 * I) I Jx, hI]
    module

variable [FiniteDimensional ℂ V]

/-- Spin comes in steps of one half. Let `Jx Jy Jz` be the rotation generators acting on the
finitely many spin states of a particle at rest. Take a state `ψ` with a definite spin `s`
along z that cannot be raised any further. Then `2 s` is one of `0, 1, 2, 3, ...`, so
`s = 0, 1/2, 1, 3/2, ...`. -/
theorem spin_is_half_integer (Jx Jy Jz : Module.End ℂ V)
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz) (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (ψ : V) (hψ : ψ ≠ 0) (s : ℂ) (hz : Jz ψ = s • ψ) (htop : (Jx + Complex.I • Jy) ψ = 0) :
    ∃ n : ℕ, 2 * s = n := by
  by_cases hJz : Jz = 0
  · refine ⟨0, ?_⟩
    rw [hJz, LinearMap.zero_apply] at hz
    rcases smul_eq_zero.mp hz.symm with h | h
    · simp [h]
    · exact absurd h hψ
  · have t := sl2_of_spin Jx Jy Jz hxy hyz hzx hJz
    have P : t.HasPrimitiveVectorWith ψ (2 * s) :=
      { ne_zero := hψ
        lie_h := by
          rw [Module.End.lie_apply, LinearMap.smul_apply, hz, smul_smul]
        lie_e := by
          rw [Module.End.lie_apply]
          exact htop }
    exact P.exists_nat

/-- The ladder of a particle of spin `s` stops. With the same hypotheses, and `2 s = n`,
stepping down from the top state with the lowering operator `Jx - i Jy` gives zero after
`n + 1` steps. So the ladder below the top state has at most `n + 1 = 2 s + 1` rungs. The
matching lower bound, that the first `2 s + 1` rungs are nonzero and linearly independent,
is `Helicity.massive_spin_states`; together they give exactly `2 s + 1` states on the
ladder. -/
theorem spin_ladder (Jx Jy Jz : Module.End ℂ V)
    (hxy : Jx * Jy - Jy * Jx = Complex.I • Jz) (hyz : Jy * Jz - Jz * Jy = Complex.I • Jx)
    (hzx : Jz * Jx - Jx * Jz = Complex.I • Jy)
    (ψ : V) (hψ : ψ ≠ 0) (s : ℂ) (hz : Jz ψ = s • ψ) (htop : (Jx + Complex.I • Jy) ψ = 0)
    (n : ℕ) (hn : 2 * s = n) : ((Jx - Complex.I • Jy) ^ (n + 1)) ψ = 0 := by
  by_cases hJz : Jz = 0
  · have hx : Jx = 0 := by
      rw [hJz, mul_zero, zero_mul, sub_zero] at hyz
      exact (smul_eq_zero.mp hyz.symm).resolve_left Complex.I_ne_zero
    have hy : Jy = 0 := by
      rw [hJz, zero_mul, mul_zero, sub_zero] at hzx
      exact (smul_eq_zero.mp hzx.symm).resolve_left Complex.I_ne_zero
    rw [hx, hy, smul_zero, sub_zero, zero_pow (Nat.add_one_ne_zero n), LinearMap.zero_apply]
  · have t := sl2_of_spin Jx Jy Jz hxy hyz hzx hJz
    have P : t.HasPrimitiveVectorWith ψ (2 * s) :=
      { ne_zero := hψ
        lie_h := by
          rw [Module.End.lie_apply, LinearMap.smul_apply, hz, smul_smul]
        lie_e := by
          rw [Module.End.lie_apply]
          exact htop }
    have h := P.pow_toEnd_f_eq_zero_of_eq_nat hn
    simpa [LieModule.toEnd_module_end] using h

end Massive

/-! ## A particle at rest: the left-over symmetries are rotations and reflections -/

/-- What is left over for a particle with mass. Let `Λ` be a symmetry of special relativity
(it keeps the interval `-t² + x² + y² + z²`), and suppose it leaves a particle at rest alone
(it fixes the energy-momentum `(1, 0, 0, 0)`). Then `Λ` does not mix time with space, and its
3×3 space block is a rotation or a reflection. The label of how a particle at rest responds
to rotations is its spin. -/
theorem little_group_massive (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : Λ.transpose * Matrix.diagonal ![-1, 1, 1, 1] * Λ = Matrix.diagonal ![-1, 1, 1, 1])
    (hfix : Λ.mulVec ![1, 0, 0, 0] = ![1, 0, 0, 0]) :
    Λ 0 0 = 1 ∧ (∀ j : Fin 4, j ≠ 0 → Λ 0 j = 0 ∧ Λ j 0 = 0) ∧
      ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        Λ 1 i * Λ 1 j + Λ 2 i * Λ 2 j + Λ 3 i * Λ 3 j = if i = j then 1 else 0 := by
  have c0 : Λ 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hfix 0
  have c1 : Λ 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hfix 1
  have c2 : Λ 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hfix 2
  have c3 : Λ 3 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hfix 3
  have e : ∀ i j : Fin 4,
      (Λ.transpose * Matrix.diagonal ![-1, 1, 1, 1] * Λ : Matrix (Fin 4) (Fin 4) ℝ) i j
        = -(Λ 0 i * Λ 0 j) + Λ 1 i * Λ 1 j + Λ 2 i * Λ 2 j + Λ 3 i * Λ 3 j := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have r : ∀ j : Fin 4, j ≠ 0 → Λ 0 j = 0 := by
    intro j hj
    have h := e 0 j
    rw [hΛ, Matrix.diagonal_apply_ne _ (Ne.symm hj), c0, c1, c2, c3] at h
    linarith
  refine ⟨c0, fun j hj => ⟨r j hj, ?_⟩, ?_⟩
  · fin_cases j <;> first | exact c1 | exact c2 | exact c3 | exact absurd rfl hj
  · intro i j hi hj
    have h := e i j
    rw [hΛ, r i hi, r j hj, Matrix.diagonal_apply] at h
    have hd : (![-1, 1, 1, 1] : Fin 4 → ℝ) i = 1 := by
      fin_cases i <;> first | exact absurd rfl hi | rfl
    rw [hd] at h
    linarith

end

end Theory.Spin
