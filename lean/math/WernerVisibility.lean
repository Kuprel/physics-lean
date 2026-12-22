import math.BellEnumeration
import math.WernerProjectors

/-!
# The projective visibility and the distinct POVM problem

The projective result includes a uniform modulus for rational approximation.
Enumeration is much too large to improve the numerical record. Determining
the value of the constant by an independent sharp evaluation remains open.
-/
namespace Theory.WernerLocality
open GrothendieckThree BellEnumeration NoisyBell Matrix Measurement
open scoped ComplexOrder
noncomputable section

def POVMLocal (X : Pair) : Prop :=
  ∀ (m n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Fin m → A → Q) (R : Fin n → B → Q),
    (∀ i, (∀ a, (P i a).PosSemidef) ∧ ∑ a, P i a = 1) →
    (∀ j, (∀ b, (R j b).PosSemidef) ∧ ∑ b, R j b = 1) → Mixture (born X P R)

theorem restrict_projective {X : Pair} (h : POVMLocal X) : ProjectorLocal X := by
  intro m n A B _ _ _ _ P R hp hr
  have pos {I : Type} [Fintype I] [DecidableEq I] {E : I → Q} (he : Projective E) (i) :
      (E i).PosSemidef := by
    have hi := Matrix.posSemidef_conjTranspose_mul_self (E i)
    rwa [(he.hermitian i).eq,he.idem] at hi
  exact h m n A B P R (fun i => ⟨pos (hp i),(hp i).complete⟩)
    (fun j => ⟨pos (hr j),(hr j).complete⟩)

end
end Theory.WernerLocality
