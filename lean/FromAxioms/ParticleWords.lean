import FromAxioms.ExchangeSpace

/-!
# Bosonic and fermionic occupation vectors

Boson orbits are arbitrary finite multisets of modes. Fermion orbits are
finite sets. The product over all ordered pairs in a word gives its sign
relative to increasing order and vanishes when two letters coincide.
-/
namespace FromAxioms.ParticleWords

open ExchangeSpace DiagonalEnergy
noncomputable section

variable {M : Type*}

def bosons (M : Type*) [DecidableEq M] : Family M (M →₀ ℕ) 1 where
  word s := (Finsupp.toMultiset s).toList
  unique i j e := by
    have h := Multiset.coe_eq_coe.mpr e
    rw [Multiset.coe_toList, Multiset.coe_toList] at h
    exact Multiset.toFinsupp.symm.injective h
  covers w := by
    left
    refine ⟨(w : Multiset M).toFinsupp, Multiset.coe_eq_coe.mp ?_⟩
    simp
  sign _ := 1
  swap := fun _ _ _ _ => (one_mul _).symm
  unit _ := by simp
  phase := by simp

theorem duplicate [DecidableEq M] {w : List M} (h : ¬w.Nodup) :
    ∃ a v, w.Perm (a :: a :: v) := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases e : b ∈ w
    · exact ⟨b,_, (List.perm_cons_erase e).cons b⟩
    obtain ⟨a,v,hv⟩ := ih (fun t => h (List.nodup_cons.mpr ⟨e,t⟩))
    exact ⟨a,b :: v,(hv.cons b).trans ((List.Perm.swap a b (a::v)).trans
      ((List.Perm.swap a b v).cons a))⟩

theorem exclusion {f : List M → ℂ} (hf : Exchange (-1) f) {w : List M} (h : ¬w.Nodup) :
    f w = 0 := by
  classical
  obtain ⟨a,v,hv⟩ := duplicate h
  have e : f (a :: a :: v) = 0 := by
    have t : f (a :: a :: v) = -1 * f (a :: a :: v) := hf [] a a v
    linear_combination t / 2
  have z := product_perm (by simp : star (-1 : ℂ) * (-1) = 1) hf hf hv
  rw [e, mul_zero] at z
  exact (mul_eq_zero.mp z).elim (fun ht => star_eq_zero.mp ht) id

variable [LinearOrder M]

def comparePhase (a b : M) : ℂ := if a < b then 1 else if b < a then -1 else 0

theorem flip (a b : M) : comparePhase a b = -comparePhase b a := by
  rcases lt_trichotomy a b with h|h|h
  · simp [comparePhase, h, h.not_gt]
  · subst b; simp [comparePhase]
  · simp [comparePhase, h, h.not_gt]

def movePast (a : M) (w : List M) := (w.map (comparePhase a)).prod

def orientation : List M → ℂ
  | [] => 1
  | a :: w => movePast a w * orientation w

theorem move_swap (c : M) (p : List M) (a b : M) (q : List M) :
    movePast c (p ++ a :: b :: q) = movePast c (p ++ b :: a :: q) := by
  simp only [movePast, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  ring

theorem sign_swap : Exchange (-1) (orientation (M := M)) := by
  intro p a b q
  induction p with
  | nil =>
    simp only [List.nil_append, orientation, movePast, List.map_cons, List.prod_cons]
    rw [flip a b]
    ring
  | cons c p ih =>
    rw [List.cons_append, List.cons_append, orientation, move_swap, ih, orientation]
    ring

theorem increasing {w : List M} (h : w.Pairwise (· < ·)) : orientation w = 1 := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have e : movePast a l = 1 := by
      apply List.prod_eq_one
      intro z hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
      simp [comparePhase,h₁ b hb]
    rw [orientation, e, ih h₂, one_mul]

def fermions (M : Type*) [LinearOrder M] : Family M (Finset M) (-1) where
  word s := s.sort (· ≤ ·)
  unique i j e := by
    have h := Multiset.coe_eq_coe.mpr e
    rw [Finset.sort_eq, Finset.sort_eq] at h
    exact Finset.val_injective h
  covers w := by
    by_cases h : w.Nodup
    · left
      exact ⟨w.toFinset, (List.perm_ext_iff_of_nodup h (Finset.sort_nodup _ _)).mpr
        (by intro x; simp)⟩
    · exact Or.inr fun _ hf => exclusion hf h
  sign := orientation
  swap := sign_swap
  unit i := by rw [increasing (Finset.sortedLT_sort i).pairwise]; simp
  phase := by simp

def symmetric (M : Type*) [DecidableEq M] : Space (M →₀ ℕ) ≃ₗᵢ[ℂ] sector M 1 :=
  states (bosons M)

def alternating (M : Type*) [LinearOrder M] : Space (Finset M) ≃ₗᵢ[ℂ] sector M (-1) :=
  states (fermions M)

omit [LinearOrder M] in
theorem boson_basis [DecidableEq M] (s : M →₀ ℕ) :
    symmetric M (ket s 1) = vector (bosons M) s := states_ket _ _

theorem fermion_basis (s : Finset M) :
    alternating M (ket s 1) = vector (fermions M) s := states_ket _ _

end
end FromAxioms.ParticleWords
