import Mathlib
import math.Irreducible

/-!
# Fermi filling for a discrete spin-orbital spectrum

The basis of the exterior power is indexed by finite sets of distinct
orbitals. After diagonalizing the one-body Hamiltonian, the energy of a basis
vector is the sum over its occupied labels. No nondegeneracy is assumed.
-/
namespace Theory.OrbitalFilling
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def energy (ε : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, ε i

/-- The two sums represent particles above and holes below the Fermi level. -/
theorem difference (ε : ι → ℝ) (S L : Finset ι) (μ : ℝ) :
    energy ε S - (energy ε L + ((S.card:ℝ)-L.card)*μ) =
      (∑ i ∈ S \ L, (ε i - μ)) + ∑ i ∈ L \ S, (μ - ε i) := by
  have aux (U V : Finset ι) : (∑ i ∈ U \ V, (ε i - μ)) +
      ∑ i ∈ U ∩ V, (ε i - μ) = ∑ i ∈ U, (ε i - μ) := by
    have z : U \ (U ∩ V) = U \ V := by ext; simp
    rw [← z]
    exact sum_sdiff inter_subset_left
  have a := aux S L
  have b := aux L S
  rw [inter_comm L S] at b
  have e : (∑ i ∈ L \ S, (μ - ε i)) = -∑ i ∈ L \ S, (ε i - μ) := by
    simp only [← Finset.sum_neg_distrib,neg_sub]
  rw [e]
  unfold energy
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at a b ⊢
  linarith

theorem lowest {ε : ℕ → ℝ} (h : Monotone ε) (N : ℕ) (S : Finset ℕ) (hc : S.card = N) :
    energy ε (range N) ≤ energy ε S := by
  have e := difference ε S (range N) (ε N)
  rw [card_range,hc,sub_self,zero_mul,add_zero] at e
  rw [← sub_nonneg,e]
  refine add_nonneg (sum_nonneg fun i hi => sub_nonneg.mpr (h ?_))
    (sum_nonneg fun i hi => sub_nonneg.mpr (h ?_))
  · exact le_of_not_gt (fun ht => (mem_sdiff.mp hi).2 (mem_range.mpr ht))
  · exact (mem_range.mp (mem_sdiff.mp hi).1).le

theorem ground {ε : ℕ → ℝ} (h : Monotone ε) (N : ℕ) :
    IsLeast {E | ∃ S : Finset ℕ, S.card = N ∧ energy ε S = E} (energy ε (range N)) := by
  refine ⟨⟨range N,card_range N,rfl⟩,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  exact lowest h N S hS

/-- A superposition has weights equal to squared Slater amplitudes. -/
theorem expectation {ε : ℕ → ℝ} (h : Monotone ε) (N : ℕ) {α : Type*}
    (S : α → Finset ℕ) (hc : ∀ a, (S a).card = N)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : HasSum p 1)
    (E : ℝ) (he : HasSum (fun a => p a * energy ε (S a)) E) :
    energy ε (range N) ≤ E := by
  simpa using hasSum_le (fun a => mul_le_mul_of_nonneg_left (lowest h N _ (hc a)) (hp a))
    (ht.mul_right (energy ε (range N))) he

theorem classify (ε : ι → ℝ) (L G S : Finset ι) (μ : ℝ) (k : ℕ)
    (hl : ∀ i, i ∈ L ↔ ε i < μ) (hg : ∀ i, i ∈ G ↔ ε i = μ)
    (hc : S.card = L.card + k) :
    energy ε S = energy ε L + k*μ ↔
    ∃ T ∈ G.powersetCard k, L ∪ T = S := by
  have e := difference ε S L μ
  rw [hc,Nat.cast_add,add_sub_cancel_left] at e
  have ha (i) (hi : i ∈ S \ L) : 0 ≤ ε i - μ :=
    sub_nonneg.mpr (not_lt.mp (fun h => (mem_sdiff.mp hi).2 ((hl i).mpr h)))
  have hb (i) (hi : i ∈ L \ S) : 0 < μ - ε i :=
    sub_pos.mpr ((hl i).mp (mem_sdiff.mp hi).1)
  constructor
  · intro he
    have a := sum_nonneg ha
    have b := sum_nonneg (fun i hi => (hb i hi).le)
    have l : L ⊆ S := by
      intro i hi
      by_contra hn
      have p := sum_pos' (fun j hj => (hb j hj).le) ⟨i,mem_sdiff.mpr ⟨hi,hn⟩,
        hb i (mem_sdiff.mpr ⟨hi,hn⟩)⟩
      linarith
    refine ⟨S \ L,mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset l,hc]; omega⟩,
      union_sdiff_of_subset l⟩
    intro i hi
    have z := (sum_eq_zero_iff_of_nonneg ha).mp (by linarith) i hi
    exact (hg i).mpr (sub_eq_zero.mp z)
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨ht,htc⟩ := mem_powersetCard.mp hT
    have d : Disjoint L T := disjoint_left.mpr fun i hL hT =>
      ((hl i).mp hL).ne ((hg i).mp (ht hT))
    unfold energy
    rw [sum_union d,sum_congr (s₂ := T) (g := fun _ => μ) rfl
      (fun i hi => (hg i).mp (ht hi)),sum_const,htc,nsmul_eq_mul]

theorem multiplicity (ε : ι → ℝ) (L G : Finset ι) (μ : ℝ) (k : ℕ)
    (hl : ∀ i, i ∈ L ↔ ε i < μ) (hg : ∀ i, i ∈ G ↔ ε i = μ) :
    ∃ C : Finset (Finset ι), C.card = G.card.choose k ∧
      ∀ S, S ∈ C ↔ S.card = L.card + k ∧ energy ε S = energy ε L + k*μ := by
  have d : Disjoint L G := disjoint_left.mpr fun i a b => ((hl i).mp a).ne ((hg i).mp b)
  have dis {T} (h : T ∈ G.powersetCard k) := d.mono_right (mem_powersetCard.mp h).1
  refine ⟨(G.powersetCard k).image (fun T => L ∪ T),?_,fun S => ?_⟩
  · rw [card_image_of_injOn,card_powersetCard]
    intro X hx Y hy e
    have f {T} (h : T ∈ G.powersetCard k) : (L ∪ T) \ L = T := by
      ext i
      have a : i ∈ T → i ∉ L := fun hi hL => disjoint_left.mp (dis h) hL hi
      simp only [mem_sdiff,mem_union]
      tauto
    exact (f hx).symm.trans ((congrArg (fun T => T \ L) e).trans (f hy))
  · rw [mem_image]
    constructor
    · rintro ⟨T,hT,rfl⟩
      have hc : (L ∪ T).card = L.card+k := by
        rw [card_union_of_disjoint (dis hT),(mem_powersetCard.mp hT).2]
      exact ⟨hc,(classify ε L G _ μ k hl hg hc).mpr ⟨T,hT,rfl⟩⟩
    · rintro ⟨hc,he⟩
      exact (classify ε L G _ μ k hl hg hc).mp he

end
end Theory.OrbitalFilling
