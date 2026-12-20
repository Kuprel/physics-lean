import math.D3Regulator
import math.D3Rigidity

/-!
# Factoring out the charge-one brane

The positive sector splits into a single ordinary oscillator and
the scalar-compatible space. The equivalence is on the completed
spaces. Keeping the oscillator in its vacuum gives the embedding
used in the rigidity test.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open OccupationEmbedding DiagonalEnergy
open scoped Classical

abbrev Positive (N : ℕ) := States (positiveCharge (N := N))
abbrev Factors (N : ℕ) := ℕ × Index (scalarPartner (N := N))
def sumEnergy {N : ℕ} (a : Factors N) := a.1 + indexDegree a.2

variable {N : ℕ}

theorem partner_positive (j : Slot N) (h : scalarPartner j) : positiveCharge j :=
  lt_of_lt_of_le (by decide : 0 < 2) ((partner_iff j).mp h)

theorem partner_zero : ¬ scalarPartner (0 : Slot N) := by simp [partner_iff]

variable [NeZero N]

def dipole (N : ℕ) [NeZero N] : Slot N := ⟨1,Nat.succ_lt_succ (NeZero.pos N)⟩

theorem removeOne (N : ℕ) [NeZero N] : Split positiveCharge scalarPartner (dipole N) := by
  refine ⟨by simp [partner_iff,dipole],fun j => ?_⟩
  rw [partner_iff,Fin.ext_iff]
  change 0 < j.val ↔ j.val = 1 ∨ 2 ≤ j.val
  omega

def factorUnitary (N : ℕ) [NeZero N] : Positive N ≃ₗᵢ[ℂ] Space (Factors N) :=
  let e := (removeOne N).split
  LinearIsometryEquiv.ofSurjective (embed e.toEmbedding) (fun x =>
    (OccupationEmbedding.range e.toEmbedding x).mpr fun j _ => e.surjective j)

theorem factor_time (t : ℝ) (x : Positive N) :
    factorUnitary N ((evolution positiveCharge).U t x) =
      (BosonLevels.flow sumEnergy).U t (factorUnitary N x) := by
  apply embed_flow (removeOne N).split.toEmbedding (p := indexDegree) (q := sumEnergy)
  intro a
  simpa only [sumEnergy,dipole,Equiv.toEmbedding_apply,mul_one] using (removeOne N).split_weight a

def sliceAtZero (N : ℕ) : Index (scalarPartner (N := N)) ↪ Factors N :=
  ⟨fun a => (0,a),fun _ _ e => congrArg Prod.snd e⟩

theorem factor_empty (x : Matched N) :
    factorUnitary N (inclusion partner_positive x) = embed (sliceAtZero N) x := by
  have e (a : Index (scalarPartner (N := N))) :
      (removeOne N).split (admit partner_positive a) = (0,a) := by
    apply (removeOne N).split.symm.injective
    rw [Equiv.symm_apply_apply]
    apply index_ext
    intro j
    change a.2.val j = ((removeOne N).pack (0,a)).2.val j
    simp [Split.entry]
  refine CyclicIsometry.determine BosonLevels.total
    (A := (factorUnitary N).toLinearIsometry.comp (inclusion partner_positive))
    (B := embed (sliceAtZero N)) (fun a => ?_) x
  change embed (removeOne N).split.toEmbedding (embed (admit partner_positive) _) = _
  rw [on_basis,on_basis,on_basis,Equiv.toEmbedding_apply,e]
  rfl

theorem factor_range (x : Positive N) :
    x ∈ Set.range (inclusion partner_positive) ↔
      ∀ a, factorUnitary N x a ≠ 0 → a.1 = 0 := by
  have w : x ∈ Set.range (inclusion partner_positive) ↔
      factorUnitary N x ∈ Set.range (embed (sliceAtZero N)) := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(factor_empty y).symm⟩
    rintro ⟨y,e⟩
    exact ⟨y,(factorUnitary N).injective ((factor_empty y).trans e)⟩
  rw [w,OccupationEmbedding.range]
  apply forall_congr'
  rintro ⟨k,a⟩
  exact forall_congr' fun _ => ⟨fun ⟨_,e⟩ => (congrArg Prod.fst e).symm,
    fun e => ⟨a,Prod.ext e.symm rfl⟩⟩

end
end Theory.Giant
