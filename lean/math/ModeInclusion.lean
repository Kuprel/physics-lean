import math.ModeQuantization
import math.OccupationEmbedding

/-!
# Selecting a family of free particle modes

The selected Fock space sits inside the space of all scalar modes by
extending occupation numbers and then amplitudes by zero.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open DiagonalEnergy Finsupp BosonLevels OccupationEmbedding
variable {I : Type} (e : I ↪ Label)

def extend : (I →₀ ℕ) ↪ Occupation := ⟨embDomain e,embDomain_injective e⟩
def includeModes := embed (extend e)

theorem include_support (v : Fock) :
    v ∈ Set.range (includeModes e) ↔ ∀ x, v x ≠ 0 → ∀ i ∈ x.support, i ∈ Set.range e := by
  rw [includeModes,OccupationEmbedding.range]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  exact mem_range_embDomain_iff e x

theorem include_basis [DecidableEq I] (a : I →₀ ℕ) :
    includeModes e (basis a) = basis (embDomain e a) := OccupationEmbedding.on_basis (extend e) a

theorem include_empty [DecidableEq I] : includeModes e (basis 0) = basis 0 := by
  rw [include_basis,embDomain_zero]

theorem include_particle [DecidableEq I] (i : I) :
    includeModes e (basis (single i 1)) = basis (single (e i) 1) := by
  rw [include_basis,embDomain_single]

theorem include_energy (q : I → ℕ) (h : ∀ i, energy (e i) = q i) (a : I →₀ ℕ) :
    total (extend e a) = weight q a := by
  change weight energy (embDomain e a) = _
  rw [weight_apply,sum_embDomain,weight_apply]
  simp only [h]

theorem include_time (q : I → ℕ) (h : ∀ i, energy (e i) = q i) (t : ℝ)
    (v : Space (I →₀ ℕ)) :
    includeModes e ((flow (fun x : I →₀ ℕ => weight q x)).U t v) = time.U t (includeModes e v) := by
  apply lp.ext
  funext x
  change fill (extend e) _ x = QuantumField.phase (t * -(total x:ℝ)) * fill (extend e) v x
  by_cases a : x ∈ Set.range (extend e)
  · obtain ⟨i,rfl⟩ := a
    rw [hit,hit,include_energy e q h]
    rfl
  rw [miss _ _ a,miss _ _ a,mul_zero]

end
end Theory.KaluzaKlein
