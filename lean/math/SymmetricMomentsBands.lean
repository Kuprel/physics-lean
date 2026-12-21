import math.SymmetricMomentsReadings

/-!
# Independent positive intervals and their exact quotients

Each endpoint is included. A point in the quotient interval lifts
to an admissible value for each of the two original readings.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  order : lo ≤ hi

namespace Band

def carrier (I : Band) := Icc I.lo I.hi

theorem upper (I : Band) : 0 < I.hi := I.pos.trans_le I.order

theorem positive {I : Band} {x : ℝ} (h : x ∈ I.carrier) : 0 < x := I.pos.trans_le h.1

def quotient (I J : Band) : Band where
  lo := I.lo / J.hi
  hi := I.hi / J.lo
  pos := div_pos I.pos J.upper
  order := div_le_div₀ I.upper.le I.order J.pos J.order

theorem lift_iff {I J : Band} {x : ℝ} :
    x ∈ (I.quotient J).carrier ↔ ∃ p ∈ I.carrier, ∃ q ∈ J.carrier, p/q = x := by
  constructor
  · intro h
    have u := positive h
    have d := (div_le_iff₀ J.upper).mp h.1
    have e := (le_div_iff₀ J.pos).mp h.2
    let q := max J.lo (I.lo/x)
    have l : J.lo ≤ q := le_max_left _ _
    have r : q ≤ J.hi := max_le J.order ((div_le_iff₀ u).mpr (by rwa [mul_comm]))
    have v := J.pos.trans_le l
    refine ⟨x*q,⟨?_,?_⟩,q,⟨l,r⟩,mul_div_cancel_right₀ _ v.ne'⟩
    · rw [mul_comm]
      exact (div_le_iff₀ u).mp (le_max_right _ _)
    unfold q
    rw [mul_max_of_nonneg _ _ u.le,mul_div_cancel₀ _ u.ne']
    exact max_le e I.order
  rintro ⟨p,h,q,k,rfl⟩
  exact ⟨div_le_div₀ (positive h).le h.1 (positive k) k.2,
    div_le_div₀ I.upper.le h.2 J.pos k.1⟩

end Band

end
end Theory.SymmetricMoments
