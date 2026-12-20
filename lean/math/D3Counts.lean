import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

/-!
# Multiplicities classify ordered lists up to permutation

Each multiplicity is a fiber cardinality. The converse uses the
disjoint union of finite sets of the prescribed sizes. This keeps
zero occupations and the number of slots explicit.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Equiv

def Pattern (α : Type*) [Fintype α] (m : ℕ) := {p : α → ℕ // ∑ j, p j = m}

namespace Pattern
variable {α : Type*} [Fintype α] {m : ℕ}

instance : CoeFun (Pattern α m) (fun _ => α → ℕ) := ⟨Subtype.val⟩

@[ext] theorem ext {p q : Pattern α m} (h : ∀ j, p j = q j) : p = q :=
  Subtype.ext (funext h)

theorem total (p : Pattern α m) : ∑ j, p j = m := p.property

variable [DecidableEq α]

def profile (a : Fin m → α) : Pattern α m :=
  ⟨fun j => Fintype.card {i // a i = j},by
    rw [← Fintype.card_sigma,Fintype.card_congr (sigmaFiberEquiv a),Fintype.card_fin]⟩

theorem onto (p : Pattern α m) : ∃ a, profile (m := m) a = p := by
  let X := Σ j, Fin (p j)
  have h : Fintype.card X = m := by
    rw [Fintype.card_sigma]
    simpa using total p
  let e : X ≃ Fin m := Fintype.equivFinOfCardEq h
  let a : Fin m → α := fun i => (e.symm i).1
  have v (j : α) (i : Fin (p j)) : a (e ⟨j,i⟩) = j := by
    unfold a
    rw [e.symm_apply_apply]
  refine ⟨a,?_⟩
  ext j
  let f : Fin (p j) → {i // a i = j} := fun i => ⟨e ⟨j,i⟩,v j i⟩
  have b : Function.Bijective f := by
    constructor
    · intro i k h
      have d : (⟨j,i⟩ : X) = ⟨j,k⟩ := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj d).2
    rintro ⟨i,hi⟩
    obtain ⟨⟨l,k⟩,rfl⟩ := e.surjective i
    rw [v] at hi
    subst l
    exact ⟨k,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f b)).symm.trans (Fintype.card_fin _)

instance finite : Finite (Pattern α m) := Finite.of_surjective profile onto

instance : Fintype (Pattern α m) := Fintype.ofFinite _

theorem permute (a : Fin m → α) (σ : Perm (Fin m)) : profile (a ∘ σ) = profile a := by
  ext j
  exact Fintype.card_congr (σ.subtypeEquiv (p := fun i => (a ∘ σ) i = j)
    (q := fun i => a i = j) (fun _ => Iff.rfl))

theorem same {a b : Fin m → α} : profile a = profile b ↔ ∃ σ : Perm (Fin m), a = b ∘ σ := by
  refine ⟨fun h => ?_,?_⟩
  · have d (j : α) : Fintype.card {i // a i = j} = Fintype.card {i // b i = j} :=
      congrArg (fun p : Pattern α m => p j) h
    let e := fun j => Fintype.equivOfCardEq (d j)
    let σ := (sigmaFiberEquiv a).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv b))
    exact ⟨σ,funext fun i => (e (a i) ⟨i,rfl⟩).property.symm⟩
  rintro ⟨σ,rfl⟩
  exact permute _ _

theorem occupied (a : Fin m → α) (j : α) : 0 < profile a j ↔ ∃ i, a i = j := by
  change 0 < Fintype.card {i // a i = j} ↔ _
  rw [Fintype.card_pos_iff,nonempty_subtype]

end Pattern
end
end Theory.Giant
