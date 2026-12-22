import math.WernerBound
import physics.WernerVisibility

/-!
# Applying a rounding certificate at the Werner threshold

This implication isolates what has to be established by the harmonic
argument and the integer verifier. All finite normalized real functionals
must be covered. The result does not assume a bound on K.
-/
namespace Theory.WernerBound
open GrothendieckThree WernerLocality
noncomputable section

theorem transfer {r : ℝ} (hr : 0 ≤ r) (cert : Certificate r) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility := by
  have h : AllLocal r := by
    intro m n a b
    apply (dual _).mpr
    intro F hf
    obtain ⟨Q,L,c,H,hq,hs,hl,hv,hm⟩ := cert m n a b F hf
    rw [map_smul,smul_eq_mul]
    exact rounding c H hr hq hs hl hv hm
  have hbound := (threshold hr).mp h
  exact ⟨(projective_threshold hr).mpr hbound, certified.1.symm ▸ hbound⟩

end
end Theory.WernerBound
