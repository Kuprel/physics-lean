import math.QuadraticImpulse
import math.QuadraticReconstruction
import math.QuadraticTomography

/-!
# A scalar source criterion for the finite-colour model

A common labelling of free time shifts and every smooth pulse suffices.
The comparison may start from different Hilbert spaces, one-particle
kernels, and colour counts. No unitary is assumed.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary CyclicIsometry Filter Topology
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  (m : Model t x f) (n : Model u x' g) {α : Act I}
  (h : Stationary α x) (k : Stationary α x')

def SameData : Prop := ∀ J, m.response h J = n.response k J

theorem source_dictionary (a : SameData m n h k) :
    ∃! T, Dictionary m.observe n.observe (f vac) (g vac) T := by
  apply of_responses m.cyclic n.cyclic m.paired n.paired
  intro w
  have d := m.readings h w
  simp only [show ∀ J, m.response h J = n.response k J from a] at d
  exact tendsto_nhds_unique d (n.readings k w)

theorem source_iff_words : SameData m n h k ↔ EqualWords f g := by
  refine ⟨fun a => ?_,response_of_words m n h k⟩
  obtain ⟨_,e,_⟩ := source_dictionary m n h k a
  exact read_words e

theorem source_iff_kernel {i : I} (v : x i ≠ 0) :
    SameData m n h k ↔ t = u ∧ ∀ i j, ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ := by
  rw [source_iff_words]
  exact ⟨fun a => ⟨parameter m.realizes n.realizes a.low v,packet_gram m.realizes n.realizes a.low⟩,
    fun a => gram_words m n a.1 a.2⟩

theorem source_unitary (a : SameData m n h k) :
    ∃! T : K ≃ₗᵢ[ℂ] E, T (f vac) = g vac ∧
      ∀ J : Pulse I, ∀ y, T (m.scatter h J y) = n.scatter k J (T y) := by
  obtain ⟨U,p⟩ := identification m n ((source_iff_words m n h k).mp a)
  have b (J : Pulse I) (y : K) : U (m.scatter h J y) = n.scatter k J (U y) :=
    driven_transport m n p h k J _ _ y
  refine ⟨U,⟨p vac,b⟩,?_⟩
  intro T q
  ext z
  apply determine (m.scattering_total h) (A := T.toLinearIsometry) (B := U.toLinearIsometry) _ z
  intro J
  change T (m.scatter h J (f vac)) = U (m.scatter h J (f vac))
  rw [q.2,b,q.1,p]

theorem distinguish {i : I} (v : x i ≠ 0) (a : t ≠ u) :
    ∃ J : Pulse I, m.response h J ≠ n.response k J := by
  by_contra! b
  exact a (((source_iff_kernel m n h k v).mp b).1)

end
end Theory.QuadraticWords
