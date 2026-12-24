import math.WilsonCentreTension

set_option autoImplicit false
open MeasureTheory Filter Topology Theory Theory.WilsonScreening Theory.WilsonVacuum
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.SpecialColour

/-! The string tension of a static charge depends only on the character of the centre of the gauge
group, at every β > 0 and in every dimension d ≥ 3. The end of the file displays the axioms. -/

namespace Final

/-- **SU(n) on ℤ^(D+3).** At every β > 0 there is an infinite-volume limit P. For every such limit
the string tension is the limit of -log W(r,T)/(rT), and two representations S and S' have the
same string tension if the generator of the centre acts in both as the same scalar c. -/
theorem centre_special (D n : ℕ) [NeZero n] {β : ℝ} (hb : 0 < β) :
    letI : Extra := ⟨D⟩
    (∃ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n), Limit (defining n) (haar n) β P →
      ∀ (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
        [Nonempty J] (S : Colour (SU n) I) (S' : Colour (SU n) J),
        (∀ r T, 0 < mean S P r T ∧ mean S P r T ≤ 1) ∧
        Tendsto (fun p : ℕ × ℕ => -Real.log (mean S P p.1 p.2) / (p.1 * p.2)) (atTop ×ˢ atTop)
          (𝓝 (tension S P)) ∧
        ∀ c : ℂ, S.ρ (centre n) = c • 1 → S'.ρ (centre n) = c • 1 →
          tension S P = tension S' P := by
  let _ : Extra := ⟨D⟩
  refine ⟨exists_limit _ _ β,fun P h I J _ _ _ _ _ _ S S' => ⟨fun r T => ⟨?_,?_⟩,?_,fun c a b => ?_⟩⟩
  · exact h.colour_pos hb defining_inj S r T
  · exact h.loops_le S r T
  · exact h.colour_tendsto hb defining_inj S
  exact special_tension h hb a b

end Final

#check @Limit.centre_loops
#check @Limit.colour_pos
#check @Limit.colour_tendsto
#check @Limit.centre_tension
#check @Limit.centre_zero
#check @special_tension
#check @special_zero

#print axioms Final.centre_special
#print axioms Limit.centre_loops
#print axioms Limit.colour_pos
#print axioms Limit.colour_area
#print axioms Limit.colour_tendsto
#print axioms Limit.centre_tension
#print axioms Limit.centre_zero
#print axioms special_tension
#print axioms special_zero
