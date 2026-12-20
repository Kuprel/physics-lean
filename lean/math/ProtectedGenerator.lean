import math.ModeQuantization
import math.EmbeddedGenerator

/-!
# The generator of simultaneous translation and rotation

Its energy is the sum of the one-particle differences E−J. The
closed generator has a nonnegative quadratic form. Vectors fixed
by the flow lie in its domain even when the two separate derivatives
are unavailable.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Stone EnergyMultiplicities

def gap (x : Occupation) := (total x:ℝ) - spin x
def corotate : Flow Fock where
  U := FockMotion.flow gap
  zero := FockMotion.zero_time _
  add := FockMotion.add_time _
  strong := FockMotion.strong_continuity _

theorem simultaneous (t : ℝ) (v : Fock) :
    corotate.U t v = rotation.U (-t) (time.U t v) := by
  apply lp.ext
  funext x
  change QuantumField.phase (t * -gap x) * v x =
    QuantumField.phase (-t * -(spin x:ℝ)) * (QuantumField.phase (t * -(total x:ℝ)) * v x)
  rw [← mul_assoc,← QuantumField.phase_add,gap]
  congr 2
  ring

theorem positive_gap : TimeEdge.Positive corotate := by
  apply TimeEdge.positive_of_support gap (LinearIsometry.id (R := ℂ) (E := Fock)) (fun _ _ => rfl)
  intro _ x _
  exact sub_nonneg.mpr (by exact_mod_cast total_bound x)

theorem fixed_level (v : Fock) : fixed v ↔ v ∈ level corotate 0 := by
  constructor
  · intro h t
    rw [simultaneous,h t,← rotation.add,neg_add_cancel,rotation.zero]
    simp [QuantumField.phase]
  · intro h t
    have e := h t
    rw [simultaneous,mul_zero,show QuantumField.phase 0 = 1 by simp [QuantumField.phase],
      one_smul] at e
    apply (rotation.U (-t)).injective
    rw [e,← rotation.add,neg_add_cancel,rotation.zero]

theorem kernel (v : Fock) : (v,0) ∈ (generator corotate).graph ↔ fixed v := by
  rw [fixed_level,level_iff,LinearPMap.mem_graph_iff]
  rw [Complex.ofReal_zero,zero_smul]
  constructor
  · rintro ⟨x,e,hx⟩
    change x.val = v at e
    subst v
    exact ⟨x.property,hx⟩
  · rintro ⟨h,hx⟩
    exact ⟨⟨v,h⟩,rfl,hx⟩

theorem energy_domain (v : Fock) :
    v ∈ (generator corotate).domain ↔ Memℓp (fun x => (gap x:ℂ) * v x) 2 :=
  TimeEdge.domain_iff_energy gap (LinearIsometry.id (R := ℂ) (E := Fock)) (fun _ _ => rfl) v

end
end Theory.KaluzaKlein
