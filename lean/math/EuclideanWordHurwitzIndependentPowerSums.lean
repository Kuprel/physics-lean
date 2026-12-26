import math.EuclideanWordHurwitzIndependent

/-!
# `cycleSum` is a product of power sums, and these products are linearly independent

For a permutation `σ` of `n` sheets, `cycleSum N σ` is defined as the sum of the monomials of the
colourings of the sheets with `N` colours that are constant on the cycles of `σ`. This file
identifies it with Mathlib's power sums `MvPolynomial.psum (Fin N) ℚ ℓ = ∑ᵢ xᵢ^ℓ` and restates
the independence theorem of `EuclideanWordHurwitzIndependent` in Mathlib's vocabulary.

* `cycleSum_eq_prod_psum`: `cycleSum N σ` is the product over the orbits of `σ` of the power
  sums `p_ℓ`, `ℓ` the number of sheets in the orbit. The orbits are indexed by their labels.
* `cycleSum_eq_psumPart`: `cycleSum N σ = MvPolynomial.psumPart (Fin N) ℚ σ.partition`, the
  product of the power sums over the parts of the cycle partition of `σ`: the cycle lengths and
  a part `1` for every fixed point. `cycleSum_eq_prod_cycleType` writes the same out.
* `exists_cyclePartition_eq`: every partition of `n` is the cycle partition of a permutation of
  `n` points.
* `linearIndependent_psumPart`: for `n ≤ N` the products of power sums `p_μ` in `N` variables,
  one for every partition `μ` of `n`, are linearly independent over `ℚ`.

The first statement holds because a colouring that is constant on the cycles is a colouring of
the orbit labels, and a sum over all colourings of a product over the labels is a product of
sums. The second follows by matching the orbits with more than one point with the cycles of `σ`
and the other orbits with the fixed points. The last one is `independent_of_le` applied to the
function `σ ↦ g(μ(σ)) / #{τ | μ(τ) = μ(σ)}` of the cycle partition `μ(σ)`, which is constant on
conjugacy classes.

Not proved here: nothing is said for fewer variables than sheets (`N < n`), where the statement
fails (with one variable `p₁² = p₂`). It is not proved that the products `p_μ` span the
symmetric polynomials of degree `n`, and no other basis of symmetric functions is treated.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-! ## Labels of the orbits -/

/-- The label of a point lies in the orbit of the point. -/
theorem sameCycle_orbitLabel {α : Type*} (ρ : Perm α) (k : α) :
    ρ.SameCycle (orbitLabel ρ k) k :=
  Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid ρ) k

/-- The label of a label is the same label. -/
theorem orbitLabel_orbitLabel {α : Type*} (ρ : Perm α) (k : α) :
    orbitLabel ρ (orbitLabel ρ k) = orbitLabel ρ k :=
  (orbitLabel_eq_iff ρ).mpr (sameCycle_orbitLabel ρ k)

/-- A point fixed by `ρ` is its own label. -/
theorem orbitLabel_of_apply_eq {α : Type*} {ρ : Perm α} {r : α} (hr : ρ r = r) :
    orbitLabel ρ r = r :=
  (sameCycle_orbitLabel ρ r).eq_of_right hr

/-- A function that is unchanged by `σ` takes the same value at a point and at its label. -/
theorem apply_orbitLabel_of_invariant {α β : Type*} [Finite α] {σ : Perm α} {f : α → β}
    (hf : ∀ k, f (σ k) = f k) (k : α) : f (orbitLabel σ k) = f k :=
  apply_eq_of_sameCycle hf (sameCycle_orbitLabel σ k)

/-- The labels of the orbits of `σ`: one chosen point in every orbit. -/
def orbitLabels {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : Finset α :=
  univ.image (orbitLabel σ)

/-- A point is a label exactly when it is its own label. -/
theorem mem_orbitLabels {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {r : α} :
    r ∈ orbitLabels σ ↔ orbitLabel σ r = r := by
  rw [orbitLabels, Finset.mem_image]
  refine ⟨fun hr => ?_, fun hr => ⟨r, Finset.mem_univ r, hr⟩⟩
  obtain ⟨k, _, rfl⟩ := hr
  exact orbitLabel_orbitLabel σ k

/-- The points with the label `r` are the points of the orbit of `r`. -/
theorem orbitLabel_eq_iff_sameCycle {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    {r : α} (hr : r ∈ orbitLabels σ) (k : α) : orbitLabel σ k = r ↔ σ.SameCycle k r := by
  have h := orbitLabel_eq_iff σ (k := k) (l := r)
  rwa [mem_orbitLabels.mp hr] at h

/-- The sizes of the orbits add up to the number of points. -/
theorem sum_card_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    ∑ r ∈ orbitLabels σ, (univ.filter fun k => orbitLabel σ k = r).card = Fintype.card α := by
  rw [orbitLabels, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_image (orbitLabel σ) univ).symm

/-- The label of a point, as an element of the set of labels. -/
def toLabel {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (k : α) : orbitLabels σ :=
  ⟨orbitLabel σ k, mem_orbitLabels.mpr (orbitLabel_orbitLabel σ k)⟩

theorem toLabel_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (k : α) :
    toLabel σ (σ k) = toLabel σ k :=
  Subtype.ext (orbitLabel_apply σ k)

theorem toLabel_coe {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (r : orbitLabels σ) :
    toLabel σ (r : α) = r :=
  Subtype.ext (mem_orbitLabels.mp r.2)

/-- The points with a given label, counted through `toLabel` or through `orbitLabel`. -/
theorem card_filter_toLabel {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (r : orbitLabels σ) :
    (univ.filter fun k => toLabel σ k = r).card =
      (univ.filter fun k => orbitLabel σ k = (r : α)).card := by
  have h : (univ.filter fun k => toLabel σ k = r) =
      univ.filter fun k => orbitLabel σ k = (r : α) :=
    Finset.filter_congr fun _ _ => Subtype.ext_iff
  rw [h]

/-! ## `cycleSum` as a product over the orbits -/

/-- The colourings that are constant on the cycles of `σ` are the colourings of the labels. -/
theorem cycleSum_eq_sum_labels {n : ℕ} (N : ℕ) (σ : Perm (Fin n)) :
    cycleSum N σ =
      ∑ h : orbitLabels σ → Fin N, ∏ k, (MvPolynomial.X (h (toLabel σ k)) : Poly N) := by
  rw [cycleSum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun (f : Fin n → Fin N) (r : orbitLabels σ) => f r.1)
    (fun (h : orbitLabels σ → Fin N) (k : Fin n) => h (toLabel σ k)) ?_ ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_univ _
  · intro h _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun k => congrArg h (toLabel_apply σ k)⟩
  · intro f hf
    funext k
    exact apply_orbitLabel_of_invariant (Finset.mem_filter.mp hf).2 k
  · intro h _
    funext r
    exact congrArg h (toLabel_coe σ r)
  · intro f hf
    refine Finset.prod_congr rfl fun k _ => ?_
    exact congrArg MvPolynomial.X
      (apply_orbitLabel_of_invariant (Finset.mem_filter.mp hf).2 k).symm

/-- The monomial of a colouring of the labels: every label contributes its variable raised to
the size of its orbit. -/
theorem prod_X_toLabel {n N : ℕ} (σ : Perm (Fin n)) (h : orbitLabels σ → Fin N) :
    ∏ k, (MvPolynomial.X (h (toLabel σ k)) : Poly N) =
      ∏ r : orbitLabels σ, (MvPolynomial.X (h r) : Poly N) ^
        (univ.filter fun k => orbitLabel σ k = (r : Fin n)).card := by
  rw [← Finset.prod_fiberwise' univ (toLabel σ) fun r => (MvPolynomial.X (h r) : Poly N)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.prod_const, card_filter_toLabel]

/-- **`cycleSum` is a product of power sums over the orbits.** For a permutation `σ` of `n`
sheets, `cycleSum N σ` is the product over the orbits of `σ` of the power sums `p_ℓ` in `N`
variables, `ℓ` the number of sheets in the orbit. The orbits are indexed by their labels. -/
theorem cycleSum_eq_prod_psum {n : ℕ} (N : ℕ) (σ : Perm (Fin n)) :
    cycleSum N σ = ∏ r ∈ orbitLabels σ,
      MvPolynomial.psum (Fin N) ℚ (univ.filter fun k => orbitLabel σ k = r).card := by
  calc cycleSum N σ
      = ∑ h : orbitLabels σ → Fin N, ∏ k, (MvPolynomial.X (h (toLabel σ k)) : Poly N) :=
        cycleSum_eq_sum_labels N σ
    _ = ∑ h : orbitLabels σ → Fin N, ∏ r : orbitLabels σ, (MvPolynomial.X (h r) : Poly N) ^
          (univ.filter fun k => orbitLabel σ k = (r : Fin n)).card :=
        Finset.sum_congr rfl fun h _ => prod_X_toLabel σ h
    _ = ∏ r : orbitLabels σ, ∑ c : Fin N, (MvPolynomial.X c : Poly N) ^
          (univ.filter fun k => orbitLabel σ k = (r : Fin n)).card :=
        (Fintype.prod_sum fun (r : orbitLabels σ) (c : Fin N) => (MvPolynomial.X c : Poly N) ^
          (univ.filter fun k => orbitLabel σ k = (r : Fin n)).card).symm
    _ = ∏ r ∈ orbitLabels σ,
          MvPolynomial.psum (Fin N) ℚ (univ.filter fun k => orbitLabel σ k = r).card :=
        Finset.prod_coe_sort (s := orbitLabels σ) (f := fun r =>
          MvPolynomial.psum (Fin N) ℚ (univ.filter fun k => orbitLabel σ k = r).card)

/-! ## Orbits, cycles and fixed points -/

/-- A point fixed by `σ` is alone in its orbit. -/
theorem card_orbit_of_apply_eq {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {r : α}
    (hr : σ r = r) : (univ.filter fun k => orbitLabel σ k = r).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨r, ?_⟩
  ext k
  rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun hk => ?_, fun hk => ⟨Finset.mem_univ k, ?_⟩⟩
  · exact ((orbitLabel_eq_iff σ).mp
      (hk.2.trans (orbitLabel_of_apply_eq hr).symm)).eq_of_right hr
  · rw [hk]
    exact orbitLabel_of_apply_eq hr

/-- The labels that are fixed by `σ` are all the fixed points of `σ`. -/
theorem filter_notMem_support_orbitLabels {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) : (orbitLabels σ).filter (fun r => r ∉ σ.supportFinset) = σ.supportFinsetᶜ := by
  ext r
  rw [Finset.mem_filter, Finset.mem_compl]
  exact ⟨fun hr => hr.2, fun hr =>
    ⟨mem_orbitLabels.mpr (orbitLabel_of_apply_eq (Perm.notMem_supportFinset_iff.mp hr)), hr⟩⟩

/-- The orbit of a label that is moved by `σ` is the support of the cycle through it. -/
theorem filter_orbitLabel_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {r : α} (hr : r ∈ orbitLabels σ) (hs : r ∈ σ.supportFinset) :
    (univ.filter fun k => orbitLabel σ k = r) = (σ.cycleOf r).supportFinset := by
  ext k
  rw [Finset.mem_filter, Perm.mem_supportFinset_cycleOf_iff, orbitLabel_eq_iff_sameCycle hr]
  exact ⟨fun hk => ⟨hk.2.symm, hs⟩, fun hk => ⟨Finset.mem_univ k, hk.1.symm⟩⟩

/-- A product over the cycle type is a product over the cycles. -/
theorem prod_map_cycleType {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (σ : Perm α) (F : ℕ → M) :
    (σ.cycleType.map F).prod = ∏ c ∈ σ.cycleFactorsFinset, F c.supportFinset.card :=
  congrArg Multiset.prod
    (Multiset.map_map F (Finset.card ∘ Perm.supportFinset) σ.cycleFactorsFinset.1)

/-- The orbits with more than one point are the supports of the cycles: a product over the
labels that are moved by `σ` is a product over the cycles of `σ`. -/
theorem prod_moved_orbitLabels {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (σ : Perm α) (F : ℕ → M) :
    ∏ r ∈ (orbitLabels σ).filter (fun r => r ∈ σ.supportFinset),
        F (univ.filter fun k => orbitLabel σ k = r).card =
      ∏ c ∈ σ.cycleFactorsFinset, F c.supportFinset.card := by
  refine Finset.prod_nbij σ.cycleOf ?_ ?_ ?_ ?_
  · intro r hr
    exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Finset.mem_filter.mp hr).2
  · intro r hr r' hr' h
    have hr1 := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hr2 := Finset.mem_filter.mp (Finset.mem_coe.mp hr')
    have h1 : r ∈ (σ.cycleOf r').supportFinset := by
      rw [← h]
      exact Perm.mem_supportFinset_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ r, hr1.2⟩
    have h2 : σ.SameCycle r' r := (Perm.mem_supportFinset_cycleOf_iff.mp h1).1
    exact ((mem_orbitLabels.mp hr1.1).symm.trans ((orbitLabel_eq_iff σ).mpr h2).symm).trans
      (mem_orbitLabels.mp hr2.1)
  · intro c hc
    have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_coe.mp hc
    obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_supportFinset
    have haσ : a ∈ σ.supportFinset := Perm.mem_cycleFactorsFinset_supportFinset_le hc' ha
    have hsame : σ.SameCycle (orbitLabel σ a) a := sameCycle_orbitLabel σ a
    refine ⟨orbitLabel σ a, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_orbitLabels.mpr (orbitLabel_orbitLabel σ a), hsame.mem_supportFinset_iff.mpr haσ⟩), ?_⟩
    rw [Equiv.Perm.cycle_is_cycleOf ha hc']
    exact hsame.cycleOf_eq
  · intro r hr
    have hr1 := Finset.mem_filter.mp hr
    rw [filter_orbitLabel_eq_support_cycleOf hr1.1 hr1.2]

/-- The orbits with one point are the fixed points: a product over the labels that are fixed by
`σ` is a power, with the number of fixed points as the exponent. -/
theorem prod_fixed_orbitLabels {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (σ : Perm α) (F : ℕ → M) :
    ∏ r ∈ (orbitLabels σ).filter (fun r => r ∉ σ.supportFinset),
        F (univ.filter fun k => orbitLabel σ k = r).card =
      F 1 ^ (Fintype.card α - σ.supportFinset.card) := by
  rw [filter_notMem_support_orbitLabels, ← Finset.card_compl, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [card_orbit_of_apply_eq (Perm.notMem_supportFinset_iff.mp (Finset.mem_compl.mp hr))]

/-- A product over the orbits splits into the cycles and the fixed points. -/
theorem prod_orbitLabels {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (σ : Perm α) (F : ℕ → M) :
    ∏ r ∈ orbitLabels σ, F (univ.filter fun k => orbitLabel σ k = r).card =
      (∏ c ∈ σ.cycleFactorsFinset, F c.supportFinset.card) *
        F 1 ^ (Fintype.card α - σ.supportFinset.card) :=
  (Finset.prod_filter_mul_prod_filter_not (orbitLabels σ) (fun r => r ∈ σ.supportFinset)
    fun r => F (univ.filter fun k => orbitLabel σ k = r).card).symm.trans
    (congrArg₂ (fun a b : M => a * b) (prod_moved_orbitLabels σ F) (prod_fixed_orbitLabels σ F))

/-! ## The cycle partition -/

/-- A product over the parts of the cycle partition `σ.partition`: the cycle type, then one
factor for every fixed point. -/
theorem prod_map_parts_partition_cycleType {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (σ : Perm α) (F : ℕ → M) :
    (σ.partition.parts.map F).prod =
      (σ.cycleType.map F).prod * F 1 ^ (Fintype.card α - σ.supportFinset.card) := by
  rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate]

/-- A product over the orbits is the product over the parts of the cycle partition. -/
theorem prod_orbitLabels_eq_prod_parts {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (σ : Perm α) (F : ℕ → M) :
    ∏ r ∈ orbitLabels σ, F (univ.filter fun k => orbitLabel σ k = r).card =
      (σ.partition.parts.map F).prod := by
  rw [prod_orbitLabels σ F, prod_map_parts_partition_cycleType σ F, prod_map_cycleType σ F]

/-- **`cycleSum` is the power-sum product of the cycle partition.** For a permutation `σ` of `n`
sheets, `cycleSum N σ` is Mathlib's `psumPart` of the partition `σ.partition`, whose parts are
the cycle lengths of `σ` and a part `1` for every fixed point. -/
theorem cycleSum_eq_psumPart {n : ℕ} (N : ℕ) (σ : Perm (Fin n)) :
    cycleSum N σ = MvPolynomial.psumPart (Fin N) ℚ σ.partition :=
  (cycleSum_eq_prod_psum N σ).trans
    (prod_orbitLabels_eq_prod_parts σ (MvPolynomial.psum (Fin N) ℚ))

/-- Written out: `cycleSum N σ` is the product of the power sums of the cycle lengths of `σ`,
times one factor `p₁` for every fixed point. -/
theorem cycleSum_eq_prod_cycleType {n : ℕ} (N : ℕ) (σ : Perm (Fin n)) :
    cycleSum N σ = (σ.cycleType.map (MvPolynomial.psum (Fin N) ℚ)).prod *
      MvPolynomial.psum (Fin N) ℚ 1 ^ (n - σ.supportFinset.card) := by
  have h := prod_map_parts_partition_cycleType σ (MvPolynomial.psum (Fin N) ℚ)
  have hn : Fintype.card (Fin n) - σ.supportFinset.card = n - σ.supportFinset.card := by
    rw [Fintype.card_fin]
  rw [hn] at h
  exact (cycleSum_eq_psumPart N σ).trans h

/-- The cycle partition of a permutation of `n` points as a partition of `n`: the cycle lengths
and a part `1` for every fixed point. It has the parts of Mathlib's `Equiv.Perm.partition`,
which is a partition of `Fintype.card (Fin n)`. -/
def cyclePartition {n : ℕ} (σ : Perm (Fin n)) : n.Partition where
  parts := σ.partition.parts
  parts_pos := fun hi => σ.partition.parts_pos hi
  parts_sum := σ.partition.parts_sum.trans (Fintype.card_fin n)

theorem cyclePartition_parts {n : ℕ} (σ : Perm (Fin n)) :
    (cyclePartition σ).parts = σ.partition.parts :=
  rfl

/-- Conjugate permutations have the same cycle partition. -/
theorem cyclePartition_conj {n : ℕ} (σ π : Perm (Fin n)) :
    cyclePartition (π * σ * π⁻¹) = cyclePartition σ := by
  have h : IsConj σ (π * σ * π⁻¹) := isConj_iff.mpr ⟨π, rfl⟩
  refine Nat.Partition.ext ?_
  rw [cyclePartition_parts, cyclePartition_parts]
  exact congrArg Nat.Partition.parts (Equiv.Perm.partition_eq_of_isConj.mp h).symm

/-- `cycleSum N σ` is the power-sum product of the cycle partition of `σ`. -/
theorem psumPart_cyclePartition {n : ℕ} (N : ℕ) (σ : Perm (Fin n)) :
    MvPolynomial.psumPart (Fin N) ℚ (cyclePartition σ) = cycleSum N σ :=
  ((cycleSum_eq_prod_psum N σ).trans
    (prod_orbitLabels_eq_prod_parts σ (MvPolynomial.psum (Fin N) ℚ))).symm

/-- Every partition of `n` is the cycle partition of a permutation of `n` points. -/
theorem exists_cyclePartition_eq {n : ℕ} (μ : n.Partition) :
    ∃ σ : Perm (Fin n), cyclePartition σ = μ := by
  have hsplit : (μ.parts.filter fun a => 2 ≤ a) + (μ.parts.filter fun a => ¬2 ≤ a) = μ.parts :=
    Multiset.filter_add_not (fun a => 2 ≤ a) μ.parts
  have hones : (μ.parts.filter fun a => ¬2 ≤ a) =
      Multiset.replicate (Multiset.card (μ.parts.filter fun a => ¬2 ≤ a)) 1 := by
    refine Multiset.eq_replicate_card.mpr fun b hb => ?_
    have h1 : 0 < b := μ.parts_pos (Multiset.mem_of_mem_filter hb)
    have h2 : ¬2 ≤ b := (Multiset.mem_filter.mp hb).2
    omega
  have hsum : (μ.parts.filter fun a => 2 ≤ a).sum +
      Multiset.card (μ.parts.filter fun a => ¬2 ≤ a) = n := by
    have h := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, μ.parts_sum, hones, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, mul_one] at h
    exact h
  have hle : (μ.parts.filter fun a => 2 ≤ a).sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)
    (m := μ.parts.filter fun a => 2 ≤ a)).mpr
    ⟨hle, fun a ha => (Multiset.mem_filter.mp ha).2⟩
  have hcard : Fintype.card (Fin n) - g.supportFinset.card =
      Multiset.card (μ.parts.filter fun a => ¬2 ≤ a) := by
    rw [← Equiv.Perm.sum_cycleType g, hg, Fintype.card_fin]
    omega
  refine ⟨g, Nat.Partition.ext ?_⟩
  rw [cyclePartition_parts, Equiv.Perm.parts_partition, hg, hcard, ← hones]
  exact hsplit

/-! ## Linear independence of the power-sum products -/

/-- A function of the cycle partition whose combination of the `cycleSum`s vanishes is zero. -/
theorem eq_zero_of_sum_comp_cyclePartition {n N : ℕ} (h : n ≤ N) {ψ : n.Partition → ℚ}
    (h0 : ∑ σ : Perm (Fin n), ψ (cyclePartition σ) • cycleSum N σ = 0) (μ : n.Partition) :
    ψ μ = 0 := by
  have hφ : (fun σ : Perm (Fin n) => ψ (cyclePartition σ)) ∈ classSpace n :=
    mem_classSpace.mpr fun σ π => congrArg ψ (cyclePartition_conj σ π)
  obtain ⟨σ, rfl⟩ := exists_cyclePartition_eq μ
  exact congrFun (independent_of_le h hφ h0) σ

/-- A combination of the `cycleSum`s with coefficients that depend only on the cycle partition,
collected by partition: every partition `μ` comes with the number of permutations whose cycle
partition is `μ`. -/
theorem sum_comp_cyclePartition_smul_cycleSum {n : ℕ} (N : ℕ) (ψ : n.Partition → ℚ) :
    ∑ σ : Perm (Fin n), ψ (cyclePartition σ) • cycleSum N σ =
      ∑ μ : n.Partition,
        (((univ.filter fun σ : Perm (Fin n) => cyclePartition σ = μ).card : ℚ) * ψ μ) •
          MvPolynomial.psumPart (Fin N) ℚ μ := by
  refine (Finset.sum_fiberwise (univ : Finset (Perm (Fin n))) cyclePartition
    fun σ => ψ (cyclePartition σ) • cycleSum N σ).symm.trans ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : ∀ σ ∈ univ.filter (fun σ : Perm (Fin n) => cyclePartition σ = μ),
      ψ (cyclePartition σ) • cycleSum N σ = ψ μ • MvPolynomial.psumPart (Fin N) ℚ μ := by
    intro σ hσ
    have hμ : cyclePartition σ = μ := (Finset.mem_filter.mp hσ).2
    rw [← hμ]
    exact congrArg (fun x : Poly N => ψ (cyclePartition σ) • x)
      (psumPart_cyclePartition N σ).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℚ (univ.filter fun σ : Perm (Fin n) => cyclePartition σ = μ).card
    (ψ μ • MvPolynomial.psumPart (Fin N) ℚ μ)).symm.trans (smul_smul _ _ _)

/-- **The power-sum products are linearly independent.** For `n ≤ N` the products of power sums
`p_μ = ∏ᵢ p_{μᵢ}` in `N` variables, one for every partition `μ` of `n`, are linearly independent
over `ℚ`. -/
theorem linearIndependent_psumPart {n N : ℕ} (h : n ≤ N) :
    LinearIndependent ℚ fun μ : n.Partition => MvPolynomial.psumPart (Fin N) ℚ μ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg μ
  have hc : ∀ ν : n.Partition,
      ((univ.filter fun σ : Perm (Fin n) => cyclePartition σ = ν).card : ℚ) ≠ 0 := by
    intro ν
    obtain ⟨σ, hσ⟩ := exists_cyclePartition_eq ν
    exact Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩))
  have h0 : ∑ σ : Perm (Fin n), (g (cyclePartition σ) *
      ((univ.filter fun τ : Perm (Fin n) => cyclePartition τ = cyclePartition σ).card : ℚ)⁻¹) •
        cycleSum N σ = 0 := by
    refine (sum_comp_cyclePartition_smul_cycleSum N fun ν => g ν *
      ((univ.filter fun τ : Perm (Fin n) => cyclePartition τ = ν).card : ℚ)⁻¹).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun ν _ => ?_) hg
    refine congrArg (fun x : ℚ => x • MvPolynomial.psumPart (Fin N) ℚ ν) ?_
    rw [mul_comm (g ν), ← mul_assoc, mul_inv_cancel₀ (hc ν), one_mul]
  have h1 := eq_zero_of_sum_comp_cyclePartition h (ψ := fun ν => g ν *
    ((univ.filter fun τ : Perm (Fin n) => cyclePartition τ = ν).card : ℚ)⁻¹) h0 μ
  exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero (hc μ))

end
end Theory.EuclideanWord.Hurwitz
