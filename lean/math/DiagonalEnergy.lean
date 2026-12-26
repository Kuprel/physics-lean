import Mathlib
import math.Irreducible

/-!
# A real diagonal Hamiltonian on a Hilbert space of sequences

The spectrum may be unbounded. The domain consists of precisely those
states for which multiplying the coefficients by the energy gives another
square-summable family. Testing on individual basis vectors proves maximality.
-/

namespace Theory.DiagonalEnergy

open Filter Topology Complex
open scoped InnerProductSpace ENNReal
noncomputable section

abbrev Space (J : Type*) := lp (fun _ : J => ℂ) 2

variable {J : Type*} (E : J → ℝ)

def domain : Submodule ℂ (Space J) where
  carrier := {f | Memℓp (fun j => (E j : ℂ) * f j) 2}
  zero_mem' := by simp; exact zero_memℓp
  add_mem' {f g} hf hg := by
    change Memℓp (fun j => (E j : ℂ) * f j) 2 at hf
    change Memℓp (fun j => (E j : ℂ) * g j) 2 at hg
    change Memℓp _ 2
    simpa only [FunLike.coe_add, Pi.add_apply, mul_add, ← Pi.add_def] using hf.add hg
  smul_mem' c f hf := by
    change Memℓp (fun j => (E j : ℂ) * f j) 2 at hf
    change Memℓp _ 2
    convert hf.const_smul c using 1
    funext j
    simp [FunLike.coe_smul, mul_left_comm]

def energy : Space J →ₗ.[ℂ] Space J where
  domain := domain E
  toFun :=
    { toFun := fun x => ⟨fun i => (E i : ℂ) * x.val i, x.property⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        exact mul_left_comm _ _ _ }

theorem apply (x : (energy E).domain) (i : J) :
    energy E x i = (E i : ℂ) * x.val i := rfl

section
variable [DecidableEq J]

def ket (j : J) (z : ℂ) : Space J := lp.single 2 j z

theorem scale_ket (j : J) (z : ℂ) :
    (fun i => (E i : ℂ) * ket j z i) = ⇑(ket j (E j * z)) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [ket]
  · simp [ket, lp.single_apply, Pi.single_eq_of_ne h]

theorem ket_mem (j : J) (z : ℂ) : ket j z ∈ (energy E).domain := by
  change Memℓp (fun i => (E i : ℂ) * ket j z i) 2
  rw [scale_ket]
  exact lp.memℓp (ket _ _)

theorem energy_ket (j : J) (z : ℂ) :
    energy E ⟨ket j z, ket_mem E j z⟩ = ket j (E j * z) :=
  lp.ext (scale_ket E j z)

theorem dense_of_kets (S : Submodule ℂ (Space J)) (h : ∀ j z, ket j z ∈ S) :
    Dense (S : Set (Space J)) := by
  intro f
  exact mem_closure_of_tendsto (lp.hasSum_single (by simp) f)
    (Eventually.of_forall fun _ => S.sum_mem fun j _ => h j _)

end

theorem dense : Dense ((energy E).domain : Set (Space J)) := by
  classical
  exact dense_of_kets _ (ket_mem E)

theorem symmetric : (energy E).IsFormalAdjoint (energy E) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [apply, RCLike.inner_apply, mul_assoc, mul_left_comm]

theorem adjoint_apply (x : (energy E).adjoint.domain) (i : J) :
    (energy E).adjoint x i = (E i : ℂ) * x.val i := by
  classical
  have h := LinearPMap.adjoint_isFormalAdjoint (dense E) x ⟨ket i 1, ket_mem E i 1⟩
  rw [energy_ket] at h
  apply_fun star at h
  simpa [ket, lp.inner_single_right, RCLike.inner_apply] using h

theorem self_adjoint : IsSelfAdjoint (energy E) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((symmetric E).le_adjoint (dense E))
  refine And.intro ?_ ?_
  · intro x hx
    change Memℓp (fun i => (E i : ℂ) * x i) 2
    simp_rw [← adjoint_apply E (⟨x, hx⟩ : (energy E).adjoint.domain)]
    exact lp.memℓp ((energy E).adjoint ⟨x, hx⟩)
  · intro x y h
    apply lp.ext
    funext i
    rw [adjoint_apply, apply, h]

end
end Theory.DiagonalEnergy
