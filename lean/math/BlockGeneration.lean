import math.RayPermutations

/-!
# Exact generation from actions on codimension-one faces

In each orthonormal basis suppose every unitary acting on an omitted
face has some unitary realization on the full space. There is no
prescription for the phase on the omitted ray. We cancel it by a
commutator with a lifted transposition. This gives every unitary
conjugation by finite products in dimension at least three.
-/
namespace Theory.BlockGeneration
noncomputable section
open Matrix QuantumOperations ModelOperations KadisonWigner UnitaryActions
open PhasePairs RayPermutations StateAutomorphisms Universal

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def OnFace (O : Operations (Space n)) (W : M) (k : Fin n) : Prop :=
  ∀ T : M, Tᴴ * T = 1 → conjN T (basisP k) = basisP k →
    ∃ A : M, Aᴴ * A = 1 ∧ allows O W A ∧
      ∀ X ∈ densities (Fin n), X k k = 0 → conjN A X = conjN T X

def OnFaces (O : Operations (Space n)) (W : M) : Prop := ∀ k, OnFace O W k

variable {O : Operations (Space n)} {W A T : Matrix (Fin n) (Fin n) ℂ}
  {i j k : Fin n}

theorem third (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! bad
  have sub : Finset.univ ⊆ ({i,j} : Finset (Fin n)) := by
    intro l _
    by_cases e : l = i
    · simp [e]
    simp [bad l e]
  have le := Finset.card_le_card sub
  rw [Finset.card_univ,Fintype.card_fin] at le
  by_cases e : i = j <;> simp [e] at le <;> omega

theorem same_rays (a : Aᴴ * A = 1) (t : Tᴴ * T = 1)
    (agree : ∀ X ∈ densities (Fin n), X k k = 0 → conjN A X = conjN T X) :
    ∀ l, conjN A (basisP l) = conjN T (basisP l) := by
  refine RayPermutations.complete a t k (fun l ne => agree _ (ketbra_mem (by simp)) ?_)
  simp [basisP_eq,ne]

theorem OnFace.exchange (face : OnFace O W k) (hi : k ≠ i) (hj : k ≠ j) :
    ∃ A : M, Moves A (Equiv.swap i j) ∧ allows O W A := by
  have p := permutation (Equiv.swap i j)
  obtain ⟨A,a,ha,agree⟩ := face _ p.unitary
    ((p.ray k).trans (by rw [Equiv.swap_apply_of_ne_of_ne hi hj]))
  exact ⟨A,⟨a,fun l => (same_rays a p.unitary agree l).trans (p.ray l)⟩,ha⟩

theorem OnFaces.exchanges (faces : OnFaces O W) (hn : 3 ≤ n) : Exchanges O W := by
  intro i j _
  obtain ⟨k,hi,hj⟩ := third hn i j
  exact (faces k).exchange hi hj

/-- A single coherent superposition detects the relative phase between
the two retained levels. -/
theorem probe (ne : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) :
    ∃ X ∈ densities (Fin n), X k k = 0 ∧ X i j ≠ 0 := by
  let c : ℂ := ↑(Real.sqrt (1 / 2))
  have hc : c * c = 1 / 2 := by
    unfold c
    rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : star c = c := Complex.conj_ofReal _
  let v (l) := if l = i ∨ l = j then c else 0
  have hv : star v ⬝ᵥ v = 1 := by
    unfold dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))
      (by intro l _ hl; simp at hl; simp [v,hl])]
    rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton]
    simp [v,hs,hc]
    norm_num
  exact ⟨ketbra v v,ketbra_mem hv,by simp [ketbra_apply,v,hi,hj],
    by simp [ketbra_apply,v,hs,hc]⟩

theorem diagonal_moves {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    Moves (diagonal d) 1 := by
  refine ⟨diagonal_unitary hd,fun l => ?_⟩
  ext i j
  rw [conjN_apply,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply,
    Equiv.Perm.one_apply,basisP_eq]
  by_cases a : l = i
  · subst i
    by_cases b : l = j
    · subst j
      simpa [mul_comm] using PhasePairs.cancel (hd l)
    simp [b]
  simp [a]

theorem OnFaces.relative (faces : OnFaces O W) (hn : 3 ≤ n)
    (ne : i ≠ j) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ d : Fin n → ℂ, (∀ l, ‖d l‖ = 1) ∧ allows O W (diagonal d) ∧ d i * star (d j) = z := by
  obtain ⟨k,hi,hj⟩ := third hn i j
  let p (l) := if l = i then z else 1
  have hp : ∀ l, ‖p l‖ = 1 := by intro l; unfold p; split <;> simp [hz]
  have t := diagonal_moves hp
  obtain ⟨A,a,ha,eq⟩ := faces k _ t.unitary (t.ray k)
  have h : Moves A 1 := ⟨a,fun l => (same_rays a t.unitary eq l).trans (t.ray l)⟩
  obtain ⟨d,hd,rfl⟩ := h.diagonal_form
  obtain ⟨X,hX,off,nz⟩ := probe ne hi hj
  refine ⟨d,hd,ha,mul_right_cancel₀ nz ?_⟩
  have e := congrArg (fun Z : M => Z i j) (eq X hX off)
  simp only [conjN_apply,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply] at e
  rw [mul_right_comm]
  simpa [p,ne.symm] using e

theorem commutator {d : Fin n → ℂ} (hd : ∀ l, ‖d l‖ = 1)
    (s : Moves A (Equiv.swap i j)) (ne : i ≠ j) :
    diagonal d * (A * (diagonal d)ᴴ * Aᴴ) =
      diagonal (pair i j (d i * star (d j))) := by
  rw [← conjN_apply,diagonal_conjTranspose,s.diagonal_action,diagonal_mul_diagonal]
  congr 1
  funext l
  by_cases a : l = i
  · simp [pair,a]
  by_cases b : l = j
  · simp [pair,b,ne.symm]
    exact mul_comm _ _
  simp [pair,a,b,Equiv.swap_apply_of_ne_of_ne a b]
  rw [mul_comm]
  exact PhasePairs.cancel (hd l)

theorem OnFaces.pairs (faces : OnFaces O W) (hn : 3 ≤ n) (hw : Wᴴ * W = 1)
    (ne : i ≠ j) (z : ℂ) (hz : ‖z‖ = 1) : allows O W (diagonal (pair i j z)) := by
  obtain ⟨d,hd,ha,rfl⟩ := faces.relative hn ne z hz
  have swaps := faces.exchanges hn
  obtain ⟨S,s,hs⟩ := swaps i j ne
  have hS := swaps.inverse (by omega) hw s hs
  have hD := swaps.inverse (by omega) hw (diagonal_moves hd) ha
  rw [← commutator hd s ne]
  exact ha.mul ((hs.mul hD hw).mul hS hw) hw

theorem generate (hn : 3 ≤ n) (faces : ∀ W : M, Wᴴ * W = 1 → OnFaces O W) :
    (family n).changes ≤ O.changes :=
  PhasePairs.generate (by omega) fun W hw _ _ ne => (faces W hw).pairs hn hw ne

end
end Theory.BlockGeneration
