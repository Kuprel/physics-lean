import Mathlib
import math.Irreducible

/-!
# The covering by ordered configurations

Labelling the particles turns a configuration into a list of distinct
points. The quotient forgets their order. Since no nontrivial relabelling
fixes a list, lifting a loop determines its permutation of the labels.
-/

namespace Theory.ParticleConfigurations

open Equiv
noncomputable section

abbrev Ordered (n : ℕ) (E : Type*) := {x : Fin n → E // Function.Injective x}

variable {n : ℕ} {E : Type*}

/-- Relabel by a permutation. The inverse makes this a left action. -/
instance relabel : MulAction (Perm (Fin n)) (Ordered n E) where
  smul σ x := ⟨x.val ∘ σ.symm, x.property.comp σ.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance free : IsCancelSMul (Perm (Fin n)) (Ordered n E) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro σ x h
  apply Equiv.ext
  intro i
  have e : σ.symm (σ i) = σ i := x.property (congrArg (fun y : Ordered n E => y.val (σ i)) h)
  exact (σ.symm_apply_apply i).symm.trans e |>.symm

/-- The orbit topology on unlabelled configurations. -/
abbrev Unordered (n : ℕ) (E : Type*) :=
  Quotient (MulAction.orbitRel (Perm (Fin n)) (Ordered n E))

def forget : Ordered n E → Unordered n E := Quotient.mk _

variable [TopologicalSpace E]

instance relabel_continuous : ContinuousConstSMul (Perm (Fin n)) (Ordered n E) where
  continuous_const_smul σ := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_subtypeVal

variable [T2Space E]

theorem open_configurations (n : ℕ) (E : Type*) [TopologicalSpace E] [T2Space E] :
    IsOpen {x : Fin n → E | Function.Injective x} := by
  have h : {x : Fin n → E | Function.Injective x} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {x | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hx _ _ hn e => hn (hx e), fun hx i j e => Classical.byContradiction fun hn => hx i j hn e⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

variable [LocallyCompactSpace E]

/-- Forgetting labels is a covering with one sheet per permutation. -/
theorem covering : IsQuotientCoveringMap (forget : Ordered n E → Unordered n E) (Perm (Fin n)) := by
  let _ : LocallyCompactSpace (Ordered n E) := (open_configurations n E).locallyCompactSpace
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

def labels (x : Ordered n E) : FundamentalGroup (Unordered n E) (forget x) →* Perm (Fin n) :=
  (MulEquiv.inv' (Perm (Fin n))).symm.toMonoidHom.comp
    (covering.fundamentalGroupToMulOpposite (x := forget x) ⟨x, rfl⟩)

theorem labels_surjective [PathConnectedSpace (Ordered n E)] (x : Ordered n E) :
    Function.Surjective (labels x) :=
  (MulEquiv.inv' (Perm (Fin n))).symm.surjective.comp
    (covering.fundamentalGroupToMulOpposite_surjective (x := forget x) ⟨x, rfl⟩)

/-- When the labelled space is simply connected the permutation
distinguishes all loop classes. -/
def permutationEquiv [SimplyConnectedSpace (Ordered n E)] (x : Ordered n E) :
    FundamentalGroup (Unordered n E) (forget x) ≃* Perm (Fin n) :=
  (covering.fundamentalGroupEquiv (x := forget x) ⟨x, rfl⟩).trans
    (MulEquiv.inv' (Perm (Fin n))).symm

end
end Theory.ParticleConfigurations
