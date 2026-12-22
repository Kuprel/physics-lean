import math.EuclideanWordHurwitz

/-!
# The cut-and-join identity: rearranging finite sums

Bookkeeping for the proof of the cut-and-join identity (`EuclideanWordHurwitzCutJoin`). Nothing
here is about polynomials.

* `sum_comm4`: a fourfold sum over finite types can be taken with the last two variables first.
* `sum_sum_triangle`: a double sum over `Fin N × Fin N` is the sum over the diagonal plus the sum
  over the pairs `a < b` of the two mirror terms `w a b + w b a`.
* `sum_Ioi_swap`: summing a function of the transposition `(k l)` over the pairs `k < l` is the
  same as summing it over all transpositions, because every transposition is `(k l)` for exactly
  one pair `k < l`. `mem_swaps_iff` says that `swaps n` is the set of transpositions.

The cut-and-join identity itself is not proved in this file.

The auxiliary declarations of the cut-and-join proof live in the namespace
`Theory.EuclideanWord.Hurwitz.CutJoinProof`, so that their short names cannot collide with other
files of the same subject.
-/
namespace Theory.EuclideanWord.Hurwitz.CutJoinProof
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-- A fourfold sum with the last two variables taken first. -/
theorem sum_comm4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ k, ∑ l, F a b k l = ∑ k, ∑ l, ∑ a, ∑ b, F a b k l :=
  calc ∑ a, ∑ b, ∑ k, ∑ l, F a b k l
      = ∑ a, ∑ k, ∑ b, ∑ l, F a b k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, ∑ l, F a b k l := Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ l, ∑ b, F a b k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ a, ∑ b, F a b k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A double sum over `Fin N × Fin N` is the diagonal plus, for each pair `a < b`, the two mirror
terms. -/
theorem sum_sum_triangle {N : ℕ} {M : Type*} [AddCommMonoid M] (w : Fin N → Fin N → M) :
    ∑ a, ∑ b, w a b = ∑ a, w a a + ∑ a, ∑ b ∈ Ioi a, (w a b + w b a) := by
  have h1 : ∀ a : Fin N,
      ∑ b, w a b = w a a + (∑ b ∈ Ioi a, w a b + ∑ b ∈ Iio a, w a b) := by
    intro a
    calc ∑ b, w a b
        = ∑ b ∈ ({a} : Finset (Fin N)), w a b + ∑ b ∈ ({a} : Finset (Fin N))ᶜ, w a b :=
          (Finset.sum_add_sum_compl _ _).symm
      _ = w a a + ∑ b ∈ (Ioi a).disjUnion (Iio a) (Finset.disjoint_Ioi_Iio a), w a b := by
          rw [Finset.sum_singleton, Finset.Ioi_disjUnion_Iio]
      _ = w a a + (∑ b ∈ Ioi a, w a b + ∑ b ∈ Iio a, w a b) := by
          rw [Finset.sum_disjUnion]
  have h2 : ∑ a : Fin N, ∑ b ∈ Iio a, w a b = ∑ a : Fin N, ∑ b ∈ Ioi a, w b a :=
    Finset.sum_comm' fun a b =>
      ⟨fun h => ⟨Finset.mem_Ioi.mpr (Finset.mem_Iio.mp h.2), Finset.mem_univ _⟩,
        fun h => ⟨Finset.mem_univ _, Finset.mem_Iio.mpr (Finset.mem_Ioi.mp h.1)⟩⟩
  have h3 : ∑ a, ∑ b, w a b =
      ∑ a, (w a a + (∑ b ∈ Ioi a, w a b + ∑ b ∈ Iio a, w a b)) :=
    Finset.sum_congr rfl fun a _ => h1 a
  rw [h3]
  simp only [Finset.sum_add_distrib]
  rw [h2]

/-- Membership in the finite set of transpositions. -/
theorem mem_swaps_iff {n : ℕ} {τ : Perm (Fin n)} : τ ∈ swaps n ↔ τ.IsSwap := by
  classical
  rw [swaps, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Every transposition is `(k l)` for exactly one pair `k < l`: a sum over these pairs of a
function of `(k l)` is the sum over all transpositions. -/
theorem sum_Ioi_swap {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Perm (Fin n) → M) :
    ∑ k : Fin n, ∑ l ∈ Ioi k, F (Equiv.swap k l) = ∑ τ ∈ swaps n, F τ := by
  rw [Finset.sum_sigma' univ (fun k => Ioi k) (fun k l => F (Equiv.swap k l))]
  refine Finset.sum_bij (fun x _ => Equiv.swap x.1 x.2) ?_ ?_ ?_ ?_
  · intro x hx
    have hlt : x.1 < x.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2
    exact mem_swaps_iff.mpr ⟨x.1, x.2, ne_of_lt hlt, rfl⟩
  · rintro ⟨k, l⟩ hx ⟨k', l'⟩ hy h
    have hkl : k < l := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2
    have hkl' : k' < l' := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hy).2
    have h' : Equiv.swap k l = Equiv.swap k' l' := h
    have hk : Equiv.swap k' l' k ≠ k := by
      rw [← h', Equiv.swap_apply_left]
      exact (ne_of_lt hkl).symm
    have hl : Equiv.swap k' l' l ≠ l := by
      rw [← h', Equiv.swap_apply_right]
      exact ne_of_lt hkl
    rcases Equiv.eq_or_eq_of_swap_apply_ne_self hk with h1 | h1
    · rcases Equiv.eq_or_eq_of_swap_apply_ne_self hl with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hkl)
      · subst h1
        subst h2
        rfl
    · rcases Equiv.eq_or_eq_of_swap_apply_ne_self hl with h2 | h2
      · rw [h1, h2] at hkl
        exact absurd hkl (lt_asymm hkl')
      · exact absurd (h1.trans h2.symm) (ne_of_lt hkl)
  · intro τ hτ
    obtain ⟨x, y, hxy, rfl⟩ := mem_swaps_iff.mp hτ
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr h⟩, rfl⟩
    · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr h⟩,
        Equiv.swap_comm y x⟩
  · intro x _
    rfl

end
end Theory.EuclideanWord.Hurwitz.CutJoinProof
