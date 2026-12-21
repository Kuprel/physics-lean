import math.QuadraticPulse

/-!
# The rotated bilocal is the interaction-picture generator

This identity holds on every word, including the finite-colour terms
that reconnect two distinct pairs.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies
open SingletMinor (Slots)
open PacketFamily (Act Stationary state flow flow_state)
open scoped InnerProductSpace

variable {I H K Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : ℕ}
  {x : I → H} {α : Act I} {t : ℂ} {f : Prep I → K}
  {F : Stone.Flow K} (e : ∀ s p, F.U s (f p) = f ((time α).change s p))

theorem move_prepend (u : I → I) (z : Fin 2 → I) (p : Slots k → I) :
    u ∘ prepend z p = prepend (u ∘ z) (u ∘ p) := by
  funext ⟨i,j⟩
  cases i using Fin.cases <;> rfl

include e in
theorem turn_create (s : ℝ) (z : Fin 2 → I) (p : Prep I) :
    F.U s (create z f p) = create (α.change s ∘ z) f ((time α).change s p) := by
  simp only [create,e,time,move_prepend]

include e in
theorem turn_remove (h : Stationary α x) (s : ℝ) (z : Fin 2 → I) (p : Prep I) :
    F.U s (annihilate t x z f p) =
      annihilate t x (α.change s ∘ z) f ((time α).change s p) := by
  obtain ⟨(_|l),p⟩ := p
  · simp only [annihilate,map_zero,time]
  simp only [annihilate,erasePair,map_sum,map_add,map_smul,e,time,tip,closeValue,tieValue,
    Function.comp_apply,h.invariant]
  rfl

include e in
theorem turn_field (h : Stationary α x) (s : ℝ)
    (z : Λ → Fin 2 → I) (a : Λ → ℂ) (p : Prep I) :
    F.U s (insertions z a t x f p) =
      insertions (fun j => α.change s ∘ z j) a t x f ((time α).change s p) := by
  simp only [insertions,map_sum,map_add,map_smul,turn_create e,turn_remove e h]

variable [CompleteSpace H]

include e in
theorem Pulse.interaction (J : Pulse I) (h : Stationary α x) (s : ℝ) (p : Prep I) :
    F.U (-s) (insertions J.legs (J.profile.val s) t x f ((time α).change s p)) =
      insertions ((J.path h).legs s) ((J.path h).amplitude s) t x f p := by
  rw [turn_field e h,← (time α).add,neg_add_cancel,(time α).zero]
  rfl

end
end Theory.QuadraticWords
