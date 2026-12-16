import FromAxioms.GramCompletion

/-!
# Reflection positivity and Fourier–Laplace reconstruction

Use the distribution condition of Osterwalder and Schrader, *Axioms
for Euclidean Green's Functions II*, §III. Work on test functions in
successive energy and momentum variables, restricted to nonnegative
energies. Spatial labels, packet lengths and momenta are all included
in the test indices.

V consists of sequences of packet tests. B consists of correlation
tests with a marked split into left and right words. A point q of B
supplies two packet arguments with the same energy at the split. The
reflected product is conjugate linear in its first packet. The empty
packet has zero energy. This presentation keeps the test spaces abstract
so the topology can be the Schwartz topology rather than a single norm.

The Schwinger functional is given only on the dense subspace of ordered
Fourier–Laplace tests, continuous in the induced topology. The input
positivity test is likewise confined to Euclidean packets. Extend first,
then quotient null vectors and complete. No Hilbert space, Hamiltonian
or Minkowski functional is part of the data.
-/
namespace FromAxioms.SchwingerData
open GramCompletion Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section

structure Data (V B P Q : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] where
  eval : V →ₗ[ℂ] (P → ℂ)
  test : B →ₗ[ℂ] (Q → ℂ)
  distinguish : Function.Injective eval
  determine : Function.Injective test
  left : Q → P
  right : Q → P
  energy : P → ℝ
  support : ∀ p, 0 ≤ energy p
  shared : ∀ q, energy (left q) = energy (right q)
  pair : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] B
  sew : ∀ f g q, test (pair f g) q = conj (eval f (left q)) * eval g (right q)
  continuous : Continuous (fun p : V × V => pair p.1 p.2)
  words : Submodule ℂ V
  laplace : Submodule ℂ B
  dense_words : DenseRange words.subtype
  dense_laplace : DenseRange laplace.subtypeL
  ordered : ∀ f g : words, pair f.val g.val ∈ laplace
  S : laplace →L[ℂ] ℂ
  positive : ∀ f : words, 0 ≤ (S ⟨pair f.val f.val,ordered f f⟩).re
  hermitian : ∀ f g : words,
    conj (S ⟨pair g.val f.val,ordered g f⟩) = S ⟨pair f.val g.val,ordered f g⟩
  empty : words
  normal : S ⟨pair empty.val empty.val,ordered empty empty⟩ = 1
  rest : ∀ p, energy p ≠ 0 → eval empty.val p = 0

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]

local instance sub_add (s : Submodule ℂ B) : IsUniformAddGroup s :=
  s.toAddSubgroup.isUniformAddGroup

namespace Data
variable (D : Data V B P Q)

def W : B →L[ℂ] ℂ := D.S.extend D.laplace.subtypeL

theorem restrict (b : D.laplace) : D.W b.val = D.S b :=
  D.S.extend_eq D.dense_laplace ⟨rfl⟩ b

theorem unique (w : B →L[ℂ] ℂ) (h : ∀ b : D.laplace, w b.val = D.S b) :
    D.W = w :=
  D.S.extend_unique D.dense_laplace ⟨rfl⟩ w (ContinuousLinearMap.ext h)

theorem positive_extension (v : V) : 0 ≤ (D.W (D.pair v v)).re := by
  refine D.dense_words.induction_on (p := fun f => 0 ≤ (D.W (D.pair f f)).re) v ?_ ?_
  · exact isClosed_le continuous_const (Complex.continuous_re.comp
      (D.W.continuous.comp (D.continuous.comp (continuous_id.prodMk continuous_id))))
  · intro f
    change 0 ≤ (D.W (D.pair f.val f.val)).re
    rw [D.restrict ⟨_,D.ordered f f⟩]
    exact D.positive f

theorem hermitian_extension (u v : V) :
    conj (D.W (D.pair v u)) = D.W (D.pair u v) := by
  refine D.dense_words.induction_on₂ (p := fun x y =>
    conj (D.W (D.pair y x)) = D.W (D.pair x y)) ?_ ?_ u v
  · exact isClosed_eq (continuous_star.comp (D.W.continuous.comp
      (D.continuous.comp continuous_swap))) (D.W.continuous.comp D.continuous)
  · intro f g
    change conj (D.W (D.pair g.val f.val)) = D.W (D.pair f.val g.val)
    rw [D.restrict ⟨_,D.ordered f g⟩,D.restrict ⟨_,D.ordered g f⟩]
    exact D.hermitian f g

@[instance_reducible] def core : PreInnerProductSpace.Core ℂ V where
  inner := fun u v => D.W (D.pair u v)
  conj_inner_symm := D.hermitian_extension
  re_inner_nonneg := D.positive_extension
  add_left := by intros; simp
  smul_left := by intros; simp

def space := build D.core

variable (M : Model D.core)

theorem gram (u v : V) : ⟪M.j u,M.j v⟫_ℂ = D.W (D.pair u v) := M.gram u v

theorem unit : ⟪M.j D.empty.val,M.j D.empty.val⟫_ℂ = 1 := by
  rw [D.gram,D.restrict ⟨_,D.ordered D.empty D.empty⟩]
  exact D.normal

theorem continuous_embedding [IsTopologicalAddGroup V] : Continuous M.j := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  have c : Continuous (fun v => Real.sqrt (D.W (D.pair v v)).re) :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp (D.W.continuous.comp
      (D.continuous.comp (continuous_id.prodMk continuous_id))))
  have n (v : V) : ‖M.j v‖ = Real.sqrt (D.W (D.pair v v)).re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),D.gram]; rfl
  simp_rw [n]
  simpa using! c.tendsto 0

end Data
end
end FromAxioms.SchwingerData
