import math.D3Split
import math.D3Inclusion

/-!
# Constant branes in the finite regulator

With m slots the charge-zero wave fills the unoccupied places.
Erasing the constant copies gives precisely the sectors with at
most m excited branes. Charge, inner product and time are unchanged.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open DiagonalEnergy OccupationEmbedding
open scoped Classical

variable {N : ℕ} {P : Slot N → Prop}

def positiveCharge (j : Slot N) := 0 < j.val
def padded (P : Slot N → Prop) (j : Slot N) := j = 0 ∨ P j

theorem full (N : ℕ) : padded (positiveCharge (N := N)) = fun _ => True := by
  funext j
  refine propext ⟨fun _ => trivial,fun _ => ?_⟩
  by_cases e : j.val = 0
  · exact Or.inl (Fin.ext e)
  exact Or.inr (Nat.pos_of_ne_zero e)

theorem removeZero (h : ¬ P 0) : Split (padded P) P 0 := ⟨h,fun _ => Iff.rfl⟩

variable (h : ¬ P 0) (m : ℕ)

def strip (h : ¬ P 0) (m : ℕ) : Band (padded P) m ↪ Index P where
  toFun a := ((removeZero h).split ⟨m,a⟩).2
  inj' a b e := by
    have d := (removeZero h).split_number ⟨m,a⟩
    have f := (removeZero h).split_number ⟨m,b⟩
    dsimp only at e
    rw [e] at d
    have u := Nat.add_right_cancel (d.symm.trans f)
    exact eq_of_heq (Sigma.mk.inj ((removeZero h).split.injective (Prod.ext u e))).2

theorem strip_degree (a : Band (padded P) m) :
    degree a.val = indexDegree (strip h m a) := by
  have d := (removeZero h).split_weight ⟨m,a⟩
  rw [Fin.val_zero,mul_zero,zero_add] at d
  exact d

theorem strip_range (a : Index P) : a ∈ Set.range (strip h m) ↔ a.1 ≤ m := by
  constructor
  · rintro ⟨b,rfl⟩
    have d := (removeZero h).split_number ⟨m,b⟩
    exact (Nat.le_add_left _ _).trans_eq d.symm
  intro g
  let x := (m-a.1,a)
  have w : ∃ y : Index (padded P), y.1 = m ∧ ((removeZero h).split y).2 = a := by
    refine ⟨(removeZero h).split.symm x,?_,?_⟩
    · exact ((removeZero h).number x).trans (Nat.sub_add_cancel g)
    rw [Equiv.apply_symm_apply]
  obtain ⟨⟨k,b⟩,d,e⟩ := w
  change k = m at d
  subst k
  exact ⟨b,e⟩

abbrev FiniteSpace (P : Slot N → Prop) (m : ℕ) := Space (Band (padded P) m)

def regulated (h : ¬ P 0) (m : ℕ) : FiniteSpace P m →ₗᵢ[ℂ] States P := embed (strip h m)
def finiteTime (P : Slot N → Prop) (m : ℕ) :=
  BosonLevels.flow (fun a : Band (padded P) m => degree a.val)

theorem regulated_time (t : ℝ) (x : FiniteSpace P m) :
    regulated h m ((finiteTime P m).U t x) = (evolution P).U t (regulated h m x) :=
  embed_flow (strip h m) (q := indexDegree) (strip_degree h m) t x

theorem regulated_range (v : States P) : v ∈ Set.range (regulated h m) ↔
    ∀ a, v a ≠ 0 → a.1 ≤ m := by
  rw [regulated,OccupationEmbedding.range]
  simp_rw [strip_range]

theorem nested {k : ℕ} (d : m ≤ k) : Set.range (regulated h m) ⊆ Set.range (regulated h k) := by
  intro v hv
  exact (regulated_range h k v).mpr fun a z => ((regulated_range h m v).mp hv a z).trans d

end
end Theory.Giant
