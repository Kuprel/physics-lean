import math.MaxwellReadings

/-!
# Spinor tests on spacetime

An action on rank-two spinor tests has two spin factors. Their signs
cancel on the nontrivial lift of the identity. Consequently such tests
carry an action of the ordinary proper orthochronous Poincaré group.
-/
namespace Theory
noncomputable section
open SpinFrame SpinPoincare Matrix

namespace SpinPoincare

theorem event_one (x : Four) : event (1 : Lifted) x = x := by
  change (0 : Four) + spinFrames 1 *ᵥ x = x
  rw [map_one,one_mulVec,zero_add]

theorem event_inverse (g : Lifted) (x : Four) : event g⁻¹ (event g x) = x := by
  rw [← event_mul,inv_mul_cancel,event_one]

theorem event_surjective (g : Lifted) : Function.Surjective (event g) :=
  fun x => ⟨event g⁻¹ x,by rw [← event_mul,mul_inv_cancel,event_one]⟩

theorem event_interval (g : Lifted) (x y : Four) :
    SpinStatistics.interval (event g x - event g y) = SpinStatistics.interval (x-y) := by
  rw [event,event,add_sub_add_left_eq_sub,← Matrix.mulVec_sub]
  exact SpinFrame.interval g.linear (x-y)

end SpinPoincare

namespace MaxwellReadings

/-- A rank-two spinor field paired against a test transforms by congruence. -/
def CovariantTests (ρ : Lifted →* (Test ≃ₗ[ℂ] Test)) : Prop :=
  ∀ g f b x, (spin g b)ᵀ * matrixAt (ρ g f) b (event g x) * spin g b = matrixAt f b x

variable {ρ : Lifted →* (Test ≃ₗ[ℂ] Test)}

private theorem cancel_change (g : Lifted) (f : Test) : ρ g⁻¹ (ρ g f) = f := by
  change (ρ g⁻¹ * ρ g) f = f
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

theorem CovariantTests.occupied_iff (h : CovariantTests ρ) (g : Lifted) (f : Test) (x : Four) :
    occupied (ρ g f) (event g x) ↔ occupied f x := by
  have carry (a : Lifted) (u : Test) (p : Four) :
      occupied u p → occupied (ρ a u) (event a p) := by
    rintro ⟨b,hb⟩
    refine ⟨b,fun e => hb ?_⟩
    rw [← h a u b p,e,mul_zero,zero_mul]
  refine ⟨fun hx => ?_,carry g f x⟩
  simpa only [cancel_change,event_inverse] using carry g⁻¹ _ _ hx

theorem CovariantTests.separated_iff (h : CovariantTests ρ) (g : Lifted) (f k : Test) :
    separated (ρ g f) (ρ g k) ↔ separated f k := by
  constructor
  · intro sep x y hx hy
    rw [← event_interval g]
    exact sep _ _ ((h.occupied_iff g f x).mpr hx) ((h.occupied_iff g k y).mpr hy)
  · intro sep x y
    obtain ⟨x,rfl⟩ := event_surjective g x
    obtain ⟨y,rfl⟩ := event_surjective g y
    rw [h.occupied_iff,h.occupied_iff,event_interval]
    exact sep x y

/-- Identical spacetime motions act identically on these tests. -/
theorem CovariantTests.kernel (h : CovariantTests ρ) : projection.ker ≤ ρ.ker := by
  intro g hg
  have e : projection g = 1 := hg
  have fix (x : Four) : event g x = x := by
    rw [← same_event,e,← map_one projection,same_event,event_one]
  have m : g.linear = 1 ∨ g.linear = -1 :=
    SpinFrame.kernel (congrArg Motion.linear e)
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro f
  change ρ g f = f
  funext b i j
  apply SchwartzMap.ext
  intro x
  have eq := h g f b x
  rw [fix] at eq
  have sign : spin g b = 1 ∨ spin g b = -1 := by
    rcases m with m|m
    · left
      cases b <;> simp [spin,m,mat_one]
    · right
      cases b <;> ext r s <;> simp [spin,m,mat_neg,mat_one,Matrix.one_apply]
  have same : matrixAt (ρ g f) b x = matrixAt f b x := by
    rcases sign with s|s <;> simpa only [s,transpose_neg,transpose_one,neg_mul,mul_neg,
      neg_neg,one_mul,mul_one] using eq
  exact congrArg (fun M => M i j) same

/-- The descended action is unique. No choice of preferred spin lift is required. -/
theorem CovariantTests.descends (h : CovariantTests ρ) :
    ∃! action : Ordinary →* (Test ≃ₗ[ℂ] Test), ∀ g, action (projection g) = ρ g := by
  let a := projection.liftOfSurjective SpinPoincare.onto ⟨ρ,h.kernel⟩
  have agrees (g : Lifted) : a (projection g) = ρ g :=
    projection.liftOfRightInverseAux_comp_apply _ (Function.rightInverse_surjInv SpinPoincare.onto)
      ρ h.kernel g
  refine ⟨a,agrees,fun b hb => MonoidHom.ext fun x => ?_⟩
  obtain ⟨g,rfl⟩ := SpinPoincare.onto x
  exact (hb g).trans (agrees g).symm

end MaxwellReadings
end
end Theory
