import Mathlib
import math.Irreducible

/-!
# One spanning tree controls every scale in a Hepp sector

Use the basis exchange description of the spanning trees. An exchange
inserts a chosen missing edge from another tree, deleting an edge not in
that tree. The minimum-weight basis for a strict edge ordering maximizes
the number of tree edges in every initial segment at once. Its complement
therefore realizes all the loop numbers in the flag simultaneously.
-/
namespace Theory.HeppTrees
open Finset
noncomputable section

variable {E : Type} [DecidableEq E]

structure Trees (E : Type) [DecidableEq E] where
  bases : Finset (Finset E)
  exists_tree : bases.Nonempty
  exchange : ∀ T ∈ bases, ∀ U ∈ bases, ∀ e ∈ U, e ∉ T →
    ∃ f ∈ T, f ∉ U ∧ insert e (T.erase f) ∈ bases

def hits (w : E → ℕ) (n : ℕ) (T : Finset E) : ℕ :=
  ∑ e ∈ T, if w e < n then 1 else 0

def minimal (G : Trees E) (w : E → ℕ) (T : Finset E) :=
  ∀ U ∈ G.bases, ∀ e ∈ U, e ∉ T → ∃ f ∈ T, f ∉ U ∧ w f ≤ w e

theorem unique {G : Trees E} {w : E → ℕ} (hw : Function.Injective w)
    {T U : Finset E} (ht : T ∈ G.bases) (hu : U ∈ G.bases)
    (a : minimal G w T) (b : minimal G w U) : T = U := by
  by_contra h
  have ne : ((T \ U) ∪ (U \ T)).Nonempty := by
    by_contra! hn
    apply h
    ext e
    have k : e ∉ (T \ U) ∪ (U \ T) := by simp [hn]
    simp only [mem_union,mem_sdiff] at k
    tauto
  obtain ⟨e,he,hm⟩ := exists_min_image _ w ne
  rcases mem_union.mp he with h | h
  · obtain ⟨f,hf,hg,hfe⟩ := b T ht e (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have eh := hm f (mem_union_right _ (mem_sdiff.mpr ⟨hf,hg⟩))
    exact hg ((hw (le_antisymm hfe eh)).symm ▸ (mem_sdiff.mp h).1)
  · obtain ⟨f,hf,hg,hfe⟩ := a U hu e (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have eh := hm f (mem_union_left _ (mem_sdiff.mpr ⟨hf,hg⟩))
    exact hg ((hw (le_antisymm hfe eh)).symm ▸ (mem_sdiff.mp h).1)

namespace Trees
variable (G : Trees E) (w : E → ℕ)

def Best (T : Finset E) := ∀ U ∈ G.bases, ∀ n, hits w n U ≤ hits w n T

theorem improved {n : ℕ} {V : Finset E} (hv : V ∈ G.bases) :
    ∃ T ∈ G.bases, minimal G w T ∧ hits w n V ≤ hits w n T := by
  let pool := G.bases.filter (fun T => hits w n V ≤ hits w n T)
  obtain ⟨T,hT,hmin⟩ := exists_min_image pool (fun U => ∑ e ∈ U, w e)
    ⟨V,mem_filter.mpr ⟨hv,le_rfl⟩⟩
  obtain ⟨ht,hb⟩ := mem_filter.mp hT
  refine ⟨T,ht,?_,hb⟩
  intro U hu e he en
  obtain ⟨f,hf,fu,hm⟩ := G.exchange T ht U hu e he en
  refine ⟨f,hf,fu,?_⟩
  by_contra! h
  have hn : e ∉ T.erase f := fun k => en (mem_of_mem_erase k)
  have hi : hits w n T ≤ hits w n (insert e (T.erase f)) := by
    unfold hits
    rw [sum_insert hn,← sum_erase_add T _ hf]
    split_ifs <;> omega
  have := hmin _ (mem_filter.mpr ⟨hm,hb.trans hi⟩)
  rw [sum_insert hn,← sum_erase_add T _ hf] at this
  omega

theorem greedy (hw : Function.Injective w) : ∃ T ∈ G.bases, G.Best w T := by
  obtain ⟨V,hv⟩ := G.exists_tree
  obtain ⟨T,ht,h,_⟩ := G.improved w (n := 0) hv
  refine ⟨T,ht,fun U hu n => ?_⟩
  obtain ⟨B,hb,k,he⟩ := G.improved w (n := n) hu
  rwa [unique hw hb ht k h] at he

end Trees
end
end Theory.HeppTrees
