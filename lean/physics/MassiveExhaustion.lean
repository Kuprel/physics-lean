import math.MassiveExhaustion
import physics.ParticleSpectrum

/-!
# Exhaustion of the massive internal states

Start with any strongly continuous irreducible unitary action at rest.
Integrating one column at the first nonzero tensor degree gives a
bounded map into the symmetric tensors. Left invariance intertwines
rotations. Schur's lemma normalizes the map and spin irreducibility
makes it onto.
-/

namespace Theory.MassiveExhaustion
open MeasureTheory SpinFrame SpinLittle SpinPower Matrix CompactMoments
open SpinMoments LittleCyclic
noncomputable section

variable {m : ℝ} {hm : 0 < m} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥(Massive hm) H} (strong : ∀ x, Continuous fun g => V g x) (v : H)

variable {n : ℕ}

theorem onto_spin [CompleteSpace H] [Nontrivial H] (cyc : Cyclic V)
    (r : ℕ) (F : H →L[ℂ] space r) (ne : ∃ x, F x ≠ 0)
    (law : ∀ g x, F (V g x) = spin hm r g (F x)) :
    ∃ T : H ≃ₗᵢ[ℂ] space r, ∀ g x, T (V g x) = spin hm r g (T x) :=
  by
    refine simple_onto (V := V) (K := ↥(space r)) cyc (spin hm r) ?_ ?_ F ne law
    · intro g y
      exact SpinPower.norm_spin hm r g y
    · intro S hS
      exact SpinWeights.irreducible hm S hS
include strong in
theorem classify [CompleteSpace H] [Nontrivial H] (cyc : Cyclic V) :
    ∃ (n : ℕ) (T : H ≃ₗᵢ[ℂ] space n), ∀ g x, T (V g x) = spin hm n g (T x) := by
  obtain ⟨w,nw⟩ := exists_ne (0 : H)
  obtain ⟨r,F,ne,law⟩ := MassiveExhaustion.inter (V := V) strong w nw
  exact ⟨r,onto_spin (V := V) cyc r F ne law⟩

end
end Theory.MassiveExhaustion
