import math.WightmanDomain

/-!
# Scalar vacuum data with a unit of imaginary time between insertions
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open WightmanDomain
open scoped InnerProductSpace

/-- A blank letter denotes one step of imaginary time. An insertion
contains a step on either side, so no two insertions ever coincide. -/
abbrev Symbol (X : Type*) := Option X
abbrev Packet (X : Type*) := Words (Symbol X)
abbrev Table (X : Type*) := List (Symbol X) → ℂ

variable {X : Type*}

def size (s : Table X) (p : Packet X) := Real.sqrt (form s p p).re

def entry (s : Table X) (a : Symbol X) (p q : Packet X) :=
  form s p (prepend a q)

def prepare : Symbol X → Module.End ℂ (Packet X)
  | none => LinearMap.id
  | some _ => prepend none

/-- Scalar inequalities on finite sums of words. All probes here are
effects, i.e. bounded between zero and the identity. The two factors
in the last bound remove the exterior time steps from a probe. -/
structure Admissible (s : Table X) : Prop where
  unit : s [] = 1
  vacuum : ∀ w, s (w ++ [none]) = s w
  positive : ∀ p, 0 ≤ (form s p p).re ∧ (form s p p).im = 0
  nonneg : ∀ a p, 0 ≤ (entry s a p p).re
  bound : ∀ a p q, ‖entry s a p q‖ ≤ size s (prepare a p) * size s (prepare a q)

variable {s : Table X}

namespace Admissible
variable (h : Admissible s)

def moments : Moments (Symbol X) := ⟨s,h.unit,h.positive⟩
abbrev space := h.moments.representation
abbrev H := h.space.F
abbrev includePacket : Packet X →ₗ[ℂ] h.H := h.space.j
def vacuumVector : h.H := h.includePacket (ket [])

theorem norm (p : Packet X) : ‖h.includePacket p‖ = size s p := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) (gram h.space p p)

theorem norm_vacuum : ‖h.vacuumVector‖ = 1 := by
  rw [vacuumVector,h.norm,size,ket,form]
  simp [Finsupp.lsum_single,Finsupp.linearCombination_single,h.unit]

theorem inner_entry (a : Symbol X) (p q : Packet X) :
    ⟪h.includePacket p,h.includePacket (prepend a q)⟫_ℂ = entry s a p q :=
  gram h.space p (prepend a q)

theorem prepend_vacuum :
    h.includePacket (prepend none (ket [])) = h.vacuumVector := by
  rw [prepend_ket]
  apply word_ext h.space
  intro w
  rw [correlation,vacuumVector,includePacket,correlation,List.append_nil]
  exact h.vacuum w.reverse

end Admissible

end
end Theory.EuclideanWord
