import Mathlib
import math.Irreducible

/-!
# Orbits of a permutation of a finite set

Elementary facts about the orbits of a permutation. They are used in
`EuclideanWordHurwitzIndependent` to prove that the products of power sums are linearly
independent. Nothing here refers to polynomials or to gauge theory.

* `apply_eq_of_sameCycle`: a function `f` with `f (σ k) = f k` for all `k` is constant on the
  orbits of `σ`.
* `orbitLabel ρ`: a chosen point in every orbit of `ρ`. Two points have the same label exactly
  when they lie in the same orbit (`orbitLabel_eq_iff`).
* `orbitPairs ρ`: the finite set of the pairs of points that lie in a common orbit of `ρ`.
* `isConj_of_sameCycle_iff`: two permutations of a finite set with the same orbits are
  conjugate. The proof compares cycle types: the supports of the cycles of a permutation are its
  orbits with more than one point, so equal orbits give equal multisets of cycle lengths.
* `exists_perm_comp_eq`: two colourings of a finite set that use every colour equally often
  differ by a permutation of the set.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

variable {α : Type*}

/-! ## Functions that are constant on the orbits -/

/-- A function that is unchanged by `σ` is unchanged by every power of `σ`. -/
theorem apply_pow_eq_of_invariant {β : Type*} {σ : Perm α} {f : α → β}
    (hf : ∀ k, f (σ k) = f k) (i : ℕ) (k : α) : f ((σ ^ i) k) = f k := by
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]

/-- A function that is unchanged by `σ` is constant on the orbits of `σ`. -/
theorem apply_eq_of_sameCycle {β : Type*} [Finite α] {σ : Perm α} {f : α → β}
    (hf : ∀ k, f (σ k) = f k) {k l : α} (h : σ.SameCycle k l) : f k = f l := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← hi, apply_pow_eq_of_invariant hf]

/-! ## A label for every orbit -/

/-- A chosen point of the orbit of `k` under `ρ`. The choice depends only on the orbit, so the
labels colour the points by their orbits. -/
def orbitLabel (ρ : Perm α) (k : α) : α :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) k).out

/-- Two points have the same label exactly when they lie in the same orbit. -/
theorem orbitLabel_eq_iff (ρ : Perm α) {k l : α} :
    orbitLabel ρ k = orbitLabel ρ l ↔ ρ.SameCycle k l :=
  Quotient.out_inj.trans Quotient.eq

/-- The labels are unchanged by `ρ`. -/
theorem orbitLabel_apply (ρ : Perm α) (k : α) : orbitLabel ρ (ρ k) = orbitLabel ρ k :=
  (orbitLabel_eq_iff ρ).mpr
    (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl ρ k))

/-! ## The orbit relation as a finite set of pairs -/

/-- The pairs of points that lie in a common orbit of `ρ`. -/
def orbitPairs [Fintype α] [DecidableEq α] (ρ : Perm α) : Finset (α × α) :=
  univ.filter fun p => ρ.SameCycle p.1 p.2

theorem mem_orbitPairs [Fintype α] [DecidableEq α] {ρ : Perm α} {k l : α} :
    (k, l) ∈ orbitPairs ρ ↔ ρ.SameCycle k l := by
  rw [orbitPairs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Permutations with the same set of orbit pairs have the same orbits. -/
theorem sameCycle_iff_of_orbitPairs_eq [Fintype α] [DecidableEq α] {σ ρ : Perm α}
    (h : orbitPairs σ = orbitPairs ρ) (k l : α) : σ.SameCycle k l ↔ ρ.SameCycle k l := by
  have h1 : (k, l) ∈ orbitPairs σ ↔ (k, l) ∈ orbitPairs ρ := by rw [h]
  exact (mem_orbitPairs.symm.trans h1).trans mem_orbitPairs

/-! ## Permutations with the same orbits are conjugate -/

/-- If every orbit of `σ` lies in an orbit of `ρ`, a point moved by `σ` is moved by `ρ`. -/
theorem mem_support_of_sameCycle_imp [Fintype α] [DecidableEq α] {σ ρ : Perm α}
    (h : ∀ k l, σ.SameCycle k l → ρ.SameCycle k l) {a : α} (ha : a ∈ σ.supportFinset) :
    a ∈ ρ.supportFinset := by
  rw [Perm.mem_supportFinset_iff] at ha ⊢
  intro hρ
  have h1 : ρ.SameCycle a (σ a) :=
    h a (σ a) (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ a))
  exact ha (h1.eq_of_left hρ).symm

/-- When `σ` and `ρ` have the same orbits, the support of every cycle of `σ` is the support of a
cycle of `ρ`. -/
theorem image_support_cycleFactorsFinset_subset [Fintype α] [DecidableEq α] {σ ρ : Perm α}
    (h : ∀ k l, σ.SameCycle k l ↔ ρ.SameCycle k l) :
    σ.cycleFactorsFinset.image Perm.supportFinset ⊆
      ρ.cycleFactorsFinset.image Perm.supportFinset := by
  intro s hs
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
  have haσ : a ∈ σ.supportFinset := Perm.mem_cycleFactorsFinset_supportFinset_le hc ha
  have haρ : a ∈ ρ.supportFinset := mem_support_of_sameCycle_imp (fun k l => (h k l).mp) haσ
  refine Finset.mem_image.mpr
    ⟨ρ.cycleOf a, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr haρ, ?_⟩
  rw [Equiv.Perm.cycle_is_cycleOf ha hc]
  ext y
  rw [Perm.mem_supportFinset_cycleOf_iff, Perm.mem_supportFinset_cycleOf_iff]
  exact ⟨fun hy => ⟨(h a y).mpr hy.1, haσ⟩, fun hy => ⟨(h a y).mp hy.1, haρ⟩⟩

/-- Two cycles of a permutation with the same support are equal. -/
theorem support_injOn_cycleFactorsFinset [Fintype α] [DecidableEq α] (σ : Perm α) :
    Set.InjOn Perm.supportFinset (σ.cycleFactorsFinset : Set (Perm α)) := by
  intro c hc d hd hcd
  obtain ⟨a, ha⟩ :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_coe.mp hc)).1.nonempty_supportFinset
  have ha' : a ∈ d.supportFinset := by
    rw [← hcd]
    exact ha
  exact (Equiv.Perm.cycle_is_cycleOf ha (Finset.mem_coe.mp hc)).trans
    (Equiv.Perm.cycle_is_cycleOf ha' (Finset.mem_coe.mp hd)).symm

/-- The cycle type of a permutation is the multiset of the sizes of the supports of its cycles,
where the supports are collected as a set. -/
theorem cycleType_eq_map_card_image [Fintype α] [DecidableEq α] (σ : Perm α) :
    σ.cycleType = (σ.cycleFactorsFinset.image Perm.supportFinset).val.map Finset.card := by
  rw [Finset.image_val_of_injOn (support_injOn_cycleFactorsFinset σ), Multiset.map_map,
    Equiv.Perm.cycleType_def]

/-- Two permutations of a finite set with the same orbits are conjugate. -/
theorem isConj_of_sameCycle_iff [Fintype α] [DecidableEq α] {σ ρ : Perm α}
    (h : ∀ k l, σ.SameCycle k l ↔ ρ.SameCycle k l) : IsConj σ ρ := by
  have himg : σ.cycleFactorsFinset.image Perm.supportFinset =
      ρ.cycleFactorsFinset.image Perm.supportFinset :=
    Finset.Subset.antisymm (image_support_cycleFactorsFinset_subset h)
      (image_support_cycleFactorsFinset_subset fun k l => (h k l).symm)
  rw [Equiv.Perm.isConj_iff_cycleType_eq, cycleType_eq_map_card_image σ,
    cycleType_eq_map_card_image ρ, himg]

/-! ## Colourings that use every colour equally often -/

/-- Two colourings of a finite set that use every colour equally often differ by a permutation
of the set. -/
theorem exists_perm_comp_eq {β : Type*} [Fintype α] [DecidableEq β] {f g : α → β}
    (h : ∀ c, (univ.filter fun k => g k = c).card = (univ.filter fun k => f k = c).card) :
    ∃ π : Perm α, ∀ k, g k = f (π k) := by
  have hc : ∀ c, Fintype.card {k // g k = c} = Fintype.card {k // f k = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h c
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (hc c)).trans
      (Equiv.sigmaFiberEquiv f)), fun k => ?_⟩
  exact ((Fintype.equivOfCardEq (hc (g k))) ⟨k, rfl⟩).2.symm

end
end Theory.EuclideanWord.Hurwitz
