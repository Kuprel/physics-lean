import Mathlib
import math.Irreducible

/-!
# Orbitals of a Hamiltonian with compact resolvent

The spatial Hilbert space may be infinite dimensional. A compact,
injective self-adjoint resolvent at a real shift specifies the graph of
the unbounded Hamiltonian. Diagonalize that resolvent before adjoining
the two spin projections.
-/
namespace Theory.ConfinedOrbitals
open Module Module.End Submodule
open scoped InnerProductSpace
noncomputable section

structure Trap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  shift : ℝ
  R : H →L[ℂ] H
  compact : IsCompactOperator R
  symmetric : R.toLinearMap.IsSymmetric
  injective : Function.Injective R

namespace Trap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Trap H)

abbrev eig (μ : ℂ) := eigenspace T.R.toLinearMap μ
abbrev Index := Σ μ : ℂ, Fin (finrank ℂ (T.eig μ))

theorem finite (μ : ℂ) : FiniteDimensional ℂ (T.eig μ) := by
  by_cases h : μ = 0
  · rw [h,eig,eigenspace_zero,LinearMap.ker_eq_bot.mpr T.injective]
    infer_instance
  exact ContinuousLinearMap.finite_dimensional_eigenspace T.compact μ h

def modes (μ : ℂ) : OrthonormalBasis (Fin (finrank ℂ (T.eig μ))) ℂ (T.eig μ) := by
  letI := T.finite μ
  exact stdOrthonormalBasis ℂ (T.eig μ)

def orbital (i : T.Index) : H := T.modes i.1 i.2

theorem orthonormal : Orthonormal ℂ T.orbital := by
  constructor
  · exact fun i => (T.modes i.1).orthonormal.1 i.2
  · rintro ⟨μ,i⟩ ⟨ν,j⟩ h
    by_cases e : μ = ν
    · subst ν
      exact (T.modes μ).orthonormal.2 (show i ≠ j by
        intro hij
        subst j
        exact h rfl)
    exact T.symmetric.orthogonalFamily_eigenspaces e (T.modes μ i) (T.modes ν j)

theorem total : (span ℂ (Set.range T.orbital))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot T.compact T.symmetric]
  apply Submodule.orthogonal_le
  refine iSup_le fun μ => ?_
  intro x hx
  let v : T.eig μ := ⟨x,hx⟩
  have eq := congrArg (fun y : T.eig μ => (y:H)) ((T.modes μ).sum_repr v)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at eq
  change _ = x at eq
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact subset_span ⟨⟨μ,i⟩,rfl⟩

def basis : HilbertBasis T.Index ℂ H := HilbertBasis.mkOfOrthogonalEqBot T.orthonormal T.total

theorem basis_eq : ⇑T.basis = T.orbital :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem spectral (i : T.Index) :
    T.R (T.orbital i) = i.1 • T.orbital i ∧ i.1 ≠ 0 ∧ (i.1.re : ℂ) = i.1 := by
  have he := (T.modes i.1 i.2).property
  have hn := T.orthonormal.ne_zero i
  have h := mem_eigenspace_iff.mp he
  exact ⟨h,fun h0 => hn (T.injective (by
    rw [show T.R (T.orbital i) = i.1 • T.orbital i from h,h0,zero_smul,map_zero])),
    Complex.conj_eq_iff_re.mp (T.symmetric.conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨he,hn⟩))⟩

def graph (x y : H) := T.R (y - (T.shift:ℂ) • x) = x
def energy (i : T.Index) : ℝ := T.shift + (i.1.re)⁻¹

theorem eigen (i : T.Index) :
    T.graph (T.orbital i) ((T.energy i : ℂ) • T.orbital i) := by
  obtain ⟨h,hn,hr⟩ := T.spectral i
  rw [graph,energy,Complex.ofReal_add,Complex.ofReal_inv,hr,add_smul,add_sub_cancel_left,
    map_smul,h,smul_smul,inv_mul_cancel₀ hn,one_smul]

abbrev Spinor (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin 2 => H)
def spin (a : T.Index × Fin 2) : Spinor H := PiLp.single 2 a.2 (T.orbital a.1)

theorem inner_spin (a : T.Index × Fin 2) (x : Spinor H) :
    ⟪T.spin a,x⟫_ℂ = ⟪T.orbital a.1,x a.2⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single a.2]
  · simp [spin]
  · intro b _ hb
    simp [spin, hb]
  · simp

theorem spin_orthonormal : Orthonormal ℂ T.spin := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,s⟩ ⟨j,t⟩
  rw [inner_spin]
  by_cases h : s = t
  · subst t
    simpa [spin] using (orthonormal_iff_ite.mp T.orthonormal i j)
  simp [spin,h]

theorem spin_total : (span ℂ (Set.range T.spin))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  ext s
  change x s = 0
  apply T.basis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply,T.basis_eq]
  exact (T.inner_spin (i,s) x).symm.trans
    ((Submodule.mem_orthogonal _ _).mp hx _ (subset_span ⟨(i,s),rfl⟩))

def spinBasis : HilbertBasis (T.Index × Fin 2) ℂ (Spinor H) :=
  HilbertBasis.mkOfOrthogonalEqBot T.spin_orthonormal T.spin_total

theorem spin_eigen (a : T.Index × Fin 2) (s : Fin 2) :
    T.graph (T.spinBasis a s) ((T.energy a.1 : ℂ) • T.spinBasis a s) := by
  rw [spinBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  by_cases h : s = a.2
  · simpa [spin,h] using T.eigen a.1
  simp [spin,h,graph]
end Trap
end
end Theory.ConfinedOrbitals
