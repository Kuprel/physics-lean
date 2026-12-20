import math.ModeInclusion
import math.ProtectedGenerator
import math.InvariantFlow

/-!
# The fixed subspace with a possible one-particle restriction

The subspace and its time translations are specified inside the
quantization of both scalar families. The extra predicate P only
limits individual occupied harmonics.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open DiagonalEnergy InvariantFlow Finsupp

def sector (P : Label → Prop) : Submodule ℂ Fock where
  carrier := {v | ∀ x, v x ≠ 0 → ∀ i ∈ x.support, i ∈ Set.range primary ∧ P i}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro u v hu hv x h
    by_cases e : u x = 0
    · exact hv x (fun f => h (by change u x + v x = 0; rw [e,f,add_zero]))
    exact hu x e
  smul_mem' := by
    intro c v hv x h
    exact hv x (fun e => h (by change c * v x = 0; rw [e,mul_zero]))

variable (P : Label → Prop)

theorem sector_iff (v : Fock) : v ∈ sector P ↔
    (v,0) ∈ (Stone.generator corotate).graph ∧ ∀ x, v x ≠ 0 → ∀ i ∈ x.support, P i := by
  rw [kernel,fixed_iff_support]
  exact ⟨fun e => ⟨fun x g i h => (e x g i h).1,fun x g i h => (e x g i h).2⟩,
    fun e x g i h => ⟨e.1 x g i h,e.2 x g i h⟩⟩

theorem sector_closed : IsClosed (sector P : Set Fock) := by
  let bad := {x : Occupation | ¬ ∀ i ∈ x.support, i ∈ Set.range primary ∧ P i}
  have e : (sector P : Set Fock) = ⋂ x ∈ bad, {v : Fock | v x = 0} := by
    ext v
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h x a => by_contra fun b => a (h x b),fun h x b => by_contra fun a => b (h x a)⟩
  rw [e]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (lp.evalCLM ℂ (fun _ : Occupation => ℂ) 2 x).continuous continuous_const

instance sector_complete : CompleteSpace (sector P) := (sector_closed P).completeSpace_coe

theorem stable : Stable time (sector P) := by
  intro t v x h
  exact v.property x (fun g => h (by
    change QuantumField.phase _ * v.val x = 0
    rw [g,mul_zero]))

def sectorFlow := restrict (stable P)

def vacuum : sector P :=
  ⟨BosonLevels.basis 0,by
    intro x hx i hi
    by_cases e : x = 0
    · simp [e] at hi
    exact (hx (by simp [BosonLevels.basis,ket,lp.single_apply,e])).elim⟩

variable {P} {I : Type} (e : I ↪ Label)
def Covers := ∀ i, i ∈ Set.range e ↔ i ∈ Set.range primary ∧ P i

variable (h : Covers (P := P) e)
include h

theorem onto_sector (v : Fock) : v ∈ Set.range (includeModes e) ↔ v ∈ sector P := by
  rw [include_support]
  exact ⟨fun g x a i b => (h i).mp (g x a i b),fun g x a i b => (h i).mpr (g x a i b)⟩

def unitaryFor : Space (I →₀ ℕ) ≃ₗᵢ[ℂ] sector P :=
  LinearIsometryEquiv.ofSurjective
    ⟨(includeModes e).toLinearMap.codRestrict (sector P) (fun v => (onto_sector e h _).mp ⟨v,rfl⟩),
      fun v => (includeModes e).norm_map v⟩
    (fun v => by
      obtain ⟨x,a⟩ := (onto_sector e h v.val).mpr v.property
      exact ⟨x,Subtype.ext a⟩)

theorem sector_vacuum [DecidableEq I] : unitaryFor e h (BosonLevels.basis 0) = vacuum P :=
  Subtype.ext (include_empty e)

theorem sector_time (q : I → ℕ) (he : ∀ i, energy (e i) = q i) (t : ℝ) (v : Space (I →₀ ℕ)) :
    unitaryFor e h ((BosonLevels.flow (fun x : I →₀ ℕ => weight q x)).U t v) =
      (sectorFlow P).U t (unitaryFor e h v) := Subtype.ext (include_time e q he t v)

end
end Theory.KaluzaKlein
