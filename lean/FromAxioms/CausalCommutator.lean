import FromAxioms.PauliJordan

/-!
# Equal-time commutators, with ℏ explicit

The separation is first time minus second time. The two momentum
insertions differentiate different time arguments. All identities are
distributional in the spatial separation.
-/

namespace FromAxioms.CausalCommutator
noncomputable section
open GreenResponse GreenImpulse Complex
open scoped SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)} (R B : Green A) (ℏ : ℝ) (g : 𝓢(X, ℝ))

def fieldField (t s : ℝ) : ℂ := (-I * ℏ) * delta R B g (t-s)
def momentumField (t s : ℝ) : ℂ := deriv (fun u => fieldField R B ℏ g u s) t
def fieldMomentum (t s : ℝ) : ℂ := deriv (fieldField R B ℏ g t) s
def momentumMomentum (t s : ℝ) : ℂ := deriv (momentumField R B ℏ g t) s

theorem locality (t s : ℝ) (h : ∀ x, ‖x‖ ≤ |t-s| → g x = 0) :
    fieldField R B ℏ g t s = 0 := by
  rw [fieldField, GreenResponse.support R B g _ h, ofReal_zero, mul_zero]

theorem left (t s : ℝ) :
    momentumField R B ℏ g t s = (-I * ℏ) * deriv (delta R B g) (t-s) := by
  rw [momentumField, (velocity R B g _).deriv]
  exact (((velocity R B g (t-s)).comp_sub_const t s).ofReal_comp.const_mul _).deriv

theorem right (t s : ℝ) :
    fieldMomentum R B ℏ g t s = (I * ℏ) * deriv (delta R B g) (t-s) := by
  rw [fieldMomentum, (velocity R B g _).deriv]
  have h := (((velocity R B g (t-s)).comp_const_sub t s).ofReal_comp.const_mul
    (-I * ℏ)).deriv
  exact h.trans (by rw [ofReal_neg, neg_mul, neg_mul_neg])

theorem both (t s : ℝ) :
    momentumMomentum R B ℏ g t s = fieldField R B ℏ (A g) t s := by
  rw [momentumMomentum, funext (left R B ℏ g t)]
  have h := (((wave R B g (t-s)).comp_const_sub t s).ofReal_comp.const_mul (-I * ℏ)).deriv
  rw [neg_neg] at h
  exact h

theorem equal_time (t : ℝ) :
    fieldField R B ℏ g t t = 0 ∧ momentumField R B ℏ g t t = -I * ℏ * g 0 ∧
    fieldMomentum R B ℏ g t t = I * ℏ * g 0 ∧ momentumMomentum R B ℏ g t t = 0 := by
  rw [left, right, both, fieldField, fieldField, sub_self, GreenResponse.zero,
    GreenResponse.zero, jump, ofReal_zero, mul_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The canonical mixed commutator also fixes the multiplier of Δ uniquely. -/
theorem normalized (hg : g 0 ≠ 0) (c : ℂ) (t : ℝ) :
    deriv (fun s => c * (delta R B g (t-s) : ℂ)) t = I * ℏ * g 0 ↔ c = -I * ℏ := by
  have h := (((velocity R B g (t-t)).comp_const_sub t t).ofReal_comp.const_mul c).deriv
  rw [h, sub_self, start, sub_zero, ofReal_neg, mul_neg, ← neg_mul]
  have h0 : (g 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg
  constructor
  · intro e
    have b := mul_right_cancel₀ h0 e
    rw [neg_mul, ← b, neg_neg]
  · intro e; rw [e]; ring

end
end FromAxioms.CausalCommutator
