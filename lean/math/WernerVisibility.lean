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

def projectiveVisibility :=
  sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)}

/-- The visibility statement, with explicit algorithms in BellEnumeration. -/
theorem certified :
    projectiveVisibility = 1 / K ∧
    ∀ n, (lo n : ℝ) ≤ projectiveVisibility ∧ projectiveVisibility ≤ (hi n : ℝ) ∧
      hi n - lo n ≤ (1/2 : ℚ)^n := by
  have e : projectiveVisibility = 1 / K := visibility
  exact ⟨e, by rw [e]; exact enclose⟩

def POVMLocal (X : Pair) : Prop :=
  ∀ (m n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Fin m → A → Q) (R : Fin n → B → Q),
    (∀ i, (∀ a, (P i a).PosSemidef) ∧ ∑ a, P i a = 1) →
    (∀ j, (∀ b, (R j b).PosSemidef) ∧ ∑ b, R j b = 1) → Mixture (born X P R)

def povmVisibility := sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ POVMLocal (state v)}

theorem restrict_projective {X : Pair} (h : POVMLocal X) : ProjectorLocal X := by
  intro m n A B _ _ _ _ P R hp hr
  have pos {I : Type} [Fintype I] [DecidableEq I] {E : I → Q} (he : Projective E) (i) :
      (E i).PosSemidef := by
    have hi := Matrix.posSemidef_conjTranspose_mul_self (E i)
    rwa [(he.hermitian i).eq,he.idem] at hi
  exact h m n A B P R (fun i => ⟨pos (hp i),(hp i).complete⟩)
    (fun j => ⟨pos (hr j),(hr j).complete⟩)

theorem povm_le : povmVisibility ≤ projectiveVisibility := by
  rw [certified.1]
  let S := {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ POVMLocal (state v)}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · have hk := K_bounds.1
    rw [h,Real.sSup_empty]
    positivity
  · exact csSup_le h fun _ hv => (projective_threshold hv.1.1).mp (restrict_projective hv.2)

end
end Theory.WernerLocality
