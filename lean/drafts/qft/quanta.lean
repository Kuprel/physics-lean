import Mathlib

namespace FromAxioms.QuantumField

open Complex Matrix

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
    Finset.mem_univ, if_true]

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
    Finset.mem_univ, if_true, smul_neg, neg_smul]

end Quanta

/-! ### States -/

section States

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M : Type*}

/-- **The energy ladder.** If a state has energy `E`, then adding a quantum of mode `j` gives
a state of energy `E + ω j`, and removing one gives a state of energy `E - ω j`. -/
theorem energy_ladder [Fintype M] [DecidableEq M] (ω : M → ℝ) (a ad : M → Module.End ℂ V)
    (hcomm : ∀ k l, a k * ad l - ad l * a k = if k = l then 1 else 0)
    (haa : ∀ k l, a k * a l = a l * a k) (hadd : ∀ k l, ad k * ad l = ad l * ad k)
    (v : V) (E : ℂ) (hv : modeEnergy ω a ad v = E • v) (j : M) :
    modeEnergy ω a ad (ad j v) = (E + ω j) • ad j v
      ∧ modeEnergy ω a ad (a j v) = (E - ω j) • a j v := by
  constructor
  · have h := congrArg (fun T : Module.End ℂ V => T v) (energy_commutator_raise ω a ad hcomm hadd j)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hv,
      map_smul] at h
    rw [add_smul, ← h]
    abel
  · have h := congrArg (fun T : Module.End ℂ V => T v) (energy_commutator_lower ω a ad hcomm haa j)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hv,
      map_smul] at h
    rw [sub_smul, sub_eq_add_neg, ← neg_smul, ← h]
    abel

/-- The state with one quantum in each mode of the list `ks`, made from the empty state `Ω`. -/
def quanta (ad : M → Module.End ℂ V) (Ω : V) (ks : List M) : V := (ks.map ad).prod Ω

/-- Making one more quantum. -/
theorem quanta_cons (ad : M → Module.End ℂ V) (Ω : V) (k : M) (ks : List M) :
    quanta ad Ω (k :: ks) = ad k (quanta ad Ω ks) := by
  simp [quanta, Module.End.mul_apply]

/-- **The empty state has the least energy a field can have.** It is the sum of `ω/2` over
the modes. -/
theorem vacuum_energy [Fintype M] (ω : M → ℝ) (a ad : M → Module.End ℂ V) (Ω : V)
    (hΩ : ∀ k, a k Ω = 0) :
    modeEnergy ω a ad Ω = (∑ k, (ω k : ℂ) / 2) • Ω := by
  rw [modeEnergy_eq]
  simp [number, Module.End.mul_apply, hΩ, LinearMap.add_apply, LinearMap.sum_apply]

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
mode cannot be told apart, and swapping two of them changes nothing. -/
theorem quanta_are_bosons (ad : M → Module.End ℂ V) (hadd : ∀ k l, ad k * ad l = ad l * ad k)
    (Ω : V) {ks ks' : List M} (h : ks.Perm ks') : quanta ad Ω ks = quanta ad Ω ks' := by
  induction h with
  | nil => rfl
  | cons k _ ih => rw [quanta_cons, quanta_cons, ih]
  | swap k l ks =>
    have h := congrArg (fun T : Module.End ℂ V => T (quanta ad Ω ks)) (hadd l k)
    simp only [Module.End.mul_apply] at h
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
    simp [h, number, Module.End.mul_apply, hΩ]
  | cons k ks ih =>
    have h := congrArg (fun T : Module.End ℂ V => T (quanta ad Ω ks))
      (number_commutator_raise a ad hcomm hadd j k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, ih, map_smul] at h
    rw [quanta_cons, eq_add_of_sub_eq h]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, List.count_cons_self]
      push_cast
      rw [add_smul, one_smul]
      exact add_comm _ _
    · rw [if_neg hjk, List.count_cons_of_ne (Ne.symm hjk)]
      simp

end States

/-! ## Quanta that exclude each other

The same construction with a plus sign in place of the minus sign. -/

section Fermi

variable {R : Type*} [Ring R] {M : Type*}

/-- **The exclusion principle.** If raising operators anticommute, raising the same mode
twice gives zero. No mode holds two quanta. -/
theorem exclusion [Algebra ℂ R] (cd : M → R) (hdd : ∀ k l, cd k * cd l + cd l * cd k = 0) (k : M) :
    cd k * cd k = 0 := by
  have h := hdd k k
  have h2 : (2 : ℂ) • (cd k * cd k) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Swapping two quanta flips the sign.** These quanta are fermions. -/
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
    rw [if_pos rfl] at h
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
  simp only [Module.End.mul_apply] at h hn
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
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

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
    simp only [LinearMap.add_apply, Module.End.mul_apply] at h
    rw [eq_sub_iff_add_eq, h]
    split_ifs <;> simp
  intro h0
  have h1 : c l (c k (cd k (cd l Ω))) = Ω := by
    rw [ap k k, if_pos rfl, ap k l, if_neg hkl, hΩ k, map_zero, sub_zero, map_zero, sub_zero,
      ap l l, if_pos rfl, hΩ l, map_zero, sub_zero]
  rw [h0, map_zero, map_zero] at h1
  exact hΩ0 h1.symm

end Fermi

end FromAxioms.QuantumField
